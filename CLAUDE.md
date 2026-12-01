# file

## Buffered-writer close (#61)

`buf_writer_close` flushes and closes but returns only the close's answer: a
failed final write is reported as success. It is kept as published, deprecated
(removal: #74), and `buf_writer_close_checked` is beside it: it returns a
`close_outcome` (`Closed`, `FlushFailed(e)`, `CloseFailed(e)`,
`FlushAndCloseFailed(flush_e, close_e)`), a linear type, so a caller must match
it with `case+`. The writer is closed in every case. `tests/dynamic/closeflush`
fails the final write with a read-only descriptor (`BadDescriptor`) and calls
both forms; `tests/static/reject/close-outcome-flush-left-out` rejects a match
without `FlushFailed`.

## Content writer and reader: the bytes of a file in the type (#76)

Keyword: content-io. `content_writer(written)` is a linear writer indexed by the
cells (array's `cells`) written to a file it made empty (`content_create`: created or
emptied, so it starts at `cnil`). A write (`content_write_byte`, `content_write` of a
frozen run, `content_write_prefix` of the first bytes of a run whose cells begin with
a chunk, by array's `HOLDS` and `CLEN`) returns the writer indexed by `APPEND(written,
chunk, both)`; `content_flush` returns it unchanged; `content_close` answers
`FILE_HOLDS(written)`, a proof that the file holds exactly those cells. A failed write,
flush or close consumes the writer (closed) and is a constructor of its own with only
the `io_error`, so no proof exists after it.

`content_reader(consumed, start, limit)` is indexed by the cells consumed from the
offset `start`, at most `limit` bytes. `content_read` into a `barr` returns the buffer
with new cells that begin with the chunk (`HOLDS`, `CLEN`) and the reader extended by
`APPEND`; the end is a constructor of its own, either the limit (`FILE_READ` and `CLEN`
of the consumed cells to the limit) or the end of the file before it (`FILE_READ`); a
failed read consumes the reader. `content_reader_open` reads from the first byte (limit
`CONTENT_READ_ALL`, the largest an int names), `content_reader_open_range` from an offset
with a limit. The names are those zip#64 declares (`content_writer`, `content_close`,
`FILE_HOLDS`, `content_reader`, `FILE_READ`, `io_error`); none is renamed.

**What is trusted** (the one place, the end of `src/lib.bats`, with the `$UNSAFE.cast`
that makes each proof; no `praxi`): that the file is made empty and nobody else writes
or changes it meanwhile; that a write acknowledged by the C call is not short (it
retries until all bytes are written, else it is a failure); that the close succeeded;
that the bytes read are the bytes the file holds at that offset; that the C call reads
at most the count asked and the limit. The index arithmetic (`APPEND`, `CELLS_EQ`,
`HOLDS`) is array's. A flush or a close that fails after bytes were written gives no
proof, though some of them are in the file.

**Tests.** `tests/dynamic/contentio` (valgrind) writes a pattern in every way, reads
it whole and in ranges (inside, past the end, after the end, limit zero), reads a
directory (a real read failure), opens a missing file, closes a reader early, copies
a file with a reader and a writer to a second file whose type proof says it holds what
the reader consumed (`append_functional` joins their `APPEND`s), and has the kernel
refuse a write (a byte written to a file of the process that takes only numbers).
`tests/static/accept/content-use` and the rejects in `tests/static/reject`:
`write-index-unchanged`, `close-proof-other-sequence`, `use-after-failed-write`,
`read-index-unchanged`, `read-proof-other-range`, `use-after-failed-read`, each with the
patsopt's error in `expect`, up to the first counter: patsopt numbers its variables
(`both$5131(12192)`) by what it has read first, and the numbers differ between this
machine and CI's run of the same fixture, so an `expect` that held them failed in CI;
the text before the first number names the error and the variable. The package has no lemma of its own, so quire's
`mutation_check.py` finds none to mutate (as in process); the mutants are the
declarations: weaken the type each reject guards and the reject is accepted, shown in
the pull request.

**Old forms.** `buf_writer` and its functions (removal: #80) and `buf_reader` and its
functions (removal: #81) are kept with their types, marked deprecated by a one-line
comment, and called by `tests/dynamic/buffered` and `tests/dynamic/closeflush`.

## Rename, remove, links and status (keyword: remove-rename, bats-lang/file#53)

So that tools need no `sh -c` (`mv`, `rm -rf`, `mkdir -p`, `ln -s`, `readlink`, `test -d`):
`file_rename`, `file_remove`, `file_remove_tree`, `file_make_directories`,
`file_make_temp_directory`, `file_symlink`, `file_read_link`, `file_info`,
`directory_emptiness` and `mode_is_executable`. All are new names beside the old; no
existing signature changed and nothing is deprecated (`file_mkdir` stays, one level, and
`tests/dynamic/dirs` calls it). Each answers with a linear datatype of its own, a
constructor for each outcome, matched with `case+`; the reason of a failure is `io_error`,
decoded once by `_io_error`, so `Unrecognized` is the errno nothing else names. A path is
`n:pos` bytes, so an empty path is a type error.

What is added to the unsafe C block (the same block and the same trust as the other
primitives: each function calls the POSIX call and reports its answer, and the type of its
result is what the C returns): `_file_rename` (rename(2)), `_file_remove` (lstat, then rmdir
or unlink), `_file_symlink`, `_file_readlink` (-100 for EINVAL, "not a symlink"), `_file_lstat`
(kind, size, permission bits, owner, with EFBIG/EOVERFLOW when a size or an owner does not fit
an int), `_file_dir_empty`, `_file_mkdirs` (every missing directory, the ones before the last
with `mode | 0300` as mkdir -p does; the ones made before a failure stay), `_file_mkdtemp`
(mode 0700, the path n + 6 bytes copied out, which the type of `out` makes room for) and the
walk of `_file_remove_tree`.

`file_remove_tree` is the dangerous one, so: it refuses the root (a path of only slashes) and
a path whose last name is `.` or `..` (outcome `TreeRefused`); a symlink is unlinked and never
entered (the walk is `openat`/`fstatat`/`unlinkat` with `O_NOFOLLOW` and
`AT_SYMLINK_NOFOLLOW`, so a directory swapped for a link during the walk is not followed
either); a directory on another device than the top (a mount point), or a top that is itself
one, is neither entered nor removed (`TreeLeftMounts`; a bind mount on the same device is not
detected); a failure does not stop the walk, it is counted and the first reason is kept
(`TreeLeftSome`), and the directories above an entry that stays stay too; a descent past 256
directories is a failure (`InvalidFilename`); a directory that gains entries during the walk
is passed again until a pass removes nothing, and only the last pass counts mounts and failures. Research behind it: GNU `rm` (`--preserve-root`
by default, refuses `.` and `..`, `--one-file-system`), Rust's `std::fs::remove_dir_all`
(descriptor-relative `unlinkat`, never follows a link, CVE-2022-21658) and Go's
`os.RemoveAll` (refuses a path ending in `.` or `..`, and walks with `unlinkat`).

Tested here: `tests/dynamic/removal` (valgrind, `no-leaks`) runs every operation on real files
in a `mkdtemp` directory and removes that with `file_remove_tree`; a failure class has a check
that fails when the class occurs (shown by injection in the pull request): a link followed
or removed through, a missing `|0300`, a name that is not a directory accepted, `.` and `..`
counted as entries, the depth limit, a top taken for a mount point, a rename that copies, and
swapped symlink arguments. The mount check of `/proc` runs where `/proc/self` exists.
Keyword remove-tree-mounts: a mount point below the top, and a failure by permission, are
tested with a tmpfs the test mounts inside its own directory with mount(8) (directly, else
`sudo -n`): one at `mt/sub` for `TreeLeftMounts`, one at `ro` remounted read-only for
`TreeLeftSome` with EROFS (an unlink the kernel refuses even to root). Where neither mount
works the test prints `SKIP mounts` with how each mount ended (a constructor name) and
passes; that is not a run of the class. A rename of `mt/f` into the mount is also checked to
answer `CrossesDevices`. The test compares outcomes by datatypes with named constructors
(`shape`, `failure`), never by numbers. The refusal of the root, the empty path and the dot names was shown by injection
with every deleting call of the walk replaced by a stand-in that deletes nothing, so a
build without the refusal cannot delete a real file (the pull request says how). Not
tested: a bind mount on the same device (not detected, as above). Rejected in `tests/static/reject` (`remove-empty-path`, `temp-directory-small-buffer`,
`read-link-index-past-buffer`, `make-directories-mode-past-bits`, `remove-tree-left-some-left-out`,
`rename-outcome-dropped`), with `accept/remove-rename-use` as the control.

## A write answers a write_outcome (keyword: write-outcome, #60)

The owner's ruling on #60 (from bats#359, a cut-short C file accepted after a failed
write): a write answers an algebraic type, not a count. `write_outcome(wanted)` is linear
(a `datavtype`, so a result dropped unread is a type error) and has four constructors:
`FullWrite(n)` (n is what was wanted), `PartialWrite(written, wanted)` (`0 < written <
wanted` in the type), `EmptyWrite` (none went and no write failed: a zero-length request, or
a write(2) of 0) and `FailedWrite(e)` (the first write failed). The errno is the `io_error`
datatype the package already decodes once (`_io_error`), and its words are `io_error_text`:
the ruling's strerror is optional, and keeping C's text would make the outcome own a buffer.

New forms beside the count forms (the overlap rule): `file_write_outcome` (beside
`file_write`; it takes `n:nat`, so a zero-length request is `EmptyWrite` with no call),
`buf_write_outcome`, `buf_write_byte_outcome` and `buf_flush_outcome` (beside `buf_write`,
`buf_write_byte` and `buf_flush`). The count forms are deprecated by a one-line comment and
removed by #121; the `buf_writer` and all its functions, the new ones too, by #80 (content-io).
`fd_copy` keeps its count: it is how many bytes the source gave, and its writes fail as
`io_error`. The content writer's writes already answer datatypes (content-io).

What a write does, from what comparable APIs do: POSIX write(2) may write fewer bytes than
asked with no error (a signal, a full disk or pipe after some bytes) and the next write
reports the failure; Rust's `Write::write` answers `Ok(n)` with n possibly short or 0, and
`write_all` retries until all went (`ErrorKind::WriteZero` for a write of 0); Go's
`io.Writer` must return an error with a short count. Here the retry of `file_write` is kept
(short writes and EINTR, `_file_write_some`), so `PartialWrite` is the bytes that went before
a write that failed or wrote nothing, and the failure is reported by the next write, as
`_file_read` already does for a read. The buffered forms answer the bytes of the call the
writer took (into its buffer or the file): a buffer write that went in part keeps the rest
pending (moved to the front, `_shift_down`), so no byte is lost, as the old forms lost the
buffer on any failure; a buffer write that failed or wrote nothing ends the call with what
was taken before it; the byte that fills the buffer is not taken when none of it went.

Tests: `tests/dynamic/writeoutcome` (valgrind) reaches every constructor: a healthy file, a
zero-length request and an empty buffer, a read-only descriptor (`BadDescriptor`),
`/dev/full` where it exists (`StorageFull`, else it prints `SKIP /dev/full`), and the file
size limit its `ulimit-f` file sets (16 of the shell's blocks, 512 or 1024 bytes), under
which a write of 65536 bytes is `PartialWrite` and the next `FailedWrite(FileTooLarge)`; the
pending bytes of a partial buffer write reach the file, in order, once the file (opened to
append) is emptied by another open; it calls the four count forms. `tests/dynamic/run.sh`
runs a test that has a `ulimit-f` file under `ulimit -S -f` with SIGXFSZ ignored, so a write
past the limit fails with EFBIG instead of killing the test (bats's `tests/full-disk` does
the same). Avenue exhausted for that shell: neither this package nor process has setrlimit
or a signal disposition, and this package does not gain C for a test (array's CLAUDE.md, the
`ulimit-v` file of its run.sh). Rejected in `tests/static/reject`: `write-outcome-dropped`,
`write-outcome-partial-left-out` and `write-outcome-partial-of-all` (accepted when the
`written < wanted` guard is dropped), with `accept/write-outcome-use` as the control.
