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

## Inode and birth time: file_info_ext (keyword: info-ext, bats-lang/file#115)

`file_info_ext(path, path_len)` is `file_info` plus the file's inode and birth time (for quire#1194's ring),
beside it: `file_info` and `file_info_outcome` keep their types, nothing is deprecated, and `tests/dynamic/infoext`
compares the two. It answers `file_info_ext_outcome` (linear, matched with `case+`): `FileInfoExt(kind, size,
mode, owner, inode, birth)` or `FileInfoExtFailed(io_error)` (decoded once by `_io_error`; `FileTooLarge` for a
size or an owner past an int, as `file_info`). A symlink is described, not followed (lstat; statx with
`AT_SYMLINK_NOFOLLOW`).

An int holds 31 bits, and an inode (st_ino) and the seconds of a time are 64, so each is a `file_u64`: four 16-bit
limbs, the most significant first, each `< 65536` in the type (`FileU64`). The birth is a `file_birth` with a
constructor for each case, never a 0 for "unknown": `BirthTime(seconds, nanoseconds)` (nanoseconds under 10^9 in
the type), `BirthNotReported` (the system or the file system gave none for this file: statx's mask lacks
`STATX_BTIME`, or the kernel has no statx), `BirthNotOnPlatform` (this platform's stat has no birth time) and
`BirthBeforeEpoch` (seconds below 0, which the unsigned limbs do not hold).

Added to the unsafe C block, in one region before `_file_dir_empty`: `_file_info_ext` (with `_file_ext_stat`,
`_file_ext_basics`, `_file_ext_birth`, `_file_limbs`). On Linux it is one `statx(2)` (`STATX_BASIC_STATS |
STATX_BTIME`), so the size, owner, inode and birth time are of one instant; glibc declares statx only under
`_GNU_SOURCE`, which the block cannot set, so the call is made by `syscall(SYS_statx)` with a local copy of the
kernel's 256-byte struct (a compile-time size check pins it); ENOSYS and EPERM (a kernel before 4.11, a sandbox's
filter) fall back to lstat with `BirthNotReported`. macOS reads `st_birthtimespec`, FreeBSD and NetBSD
`st_birthtim`, every other platform `BirthNotOnPlatform`. Trusted, as for the other primitives: that the C
reports what the kernel answered. Research: Rust's `Metadata::created` (statx's btime on Linux, an
`Unsupported` error where there is none, not a zero time), Go's `golang.org/x/sys/unix` statx, GNU coreutils
`stat --format=%w` ("-" when unknown), and statx(2) ("stx_mask ... STATX_BTIME ... if the file system does not
support it the bit is not set").

Tested: `tests/dynamic/infoext` (valgrind, `no-leaks`), in a `mkdtemp` directory, on real files: a regular file's
kind, size and inode (set, the same on a second call), a second file with another inode, a directory's, a symlink
with an inode of its own (not the target's), a rename keeping the inode and the birth time, a missing name
`NotFound`, size, mode and owner equal to `file_info`'s, and a birth time between 2019-12-31 and 2038 that is not before the
birth of a file made later, and a file made after a 2 second `sleep` born 1 to 4 seconds later (so the limbs are in order). The test requires `BirthTime` where it runs (Linux with a file system that has one;
macOS); the other constructors are covered by the static fixtures, since a file system without a birth time
cannot be made by the test. Only Linux was run for this change: the macOS and BSD branches are not run here.
Rejected in `tests/static/reject` (`info-ext-birth-left-out`, `info-ext-outcome-dropped`, `info-ext-limb-past-bits`,
`info-ext-nanoseconds-past-second`), with `accept/info-ext-use` as the control.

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

## Exclusive create (keyword: create-new, bats-lang/file#111)

`file_create_new(path, path_len, access, mode)` is open(2) with `O_CREAT | O_EXCL` (a lock file, for
quire#1194's ring): it makes the file and opens it for `access` only when no name is at path, the check and
the making being one step of the kernel, so of many processes that try one path exactly one is answered
`CreatedNew(fd)` (the open descriptor, linear, so it must be closed). `CreateNewExists` is any name already
there, a directory and a dangling symlink included (`O_EXCL` follows no link, so a link's target is never
made through it); `CreateNewFailed(io_error)` is every other failure, decoded once by `_io_error`, whose
`AlreadyExists` is the only one turned into `CreateNewExists`. The mode is `{m:nat | m <= 4095}`, as
`file_make_directories`'s. New beside the old: `file_open` and `opening` are unchanged, nothing is
deprecated. Research: Rust's `OpenOptions::create_new` (`O_CREAT | O_EXCL`, "no file is allowed to exist at
the target location, also no (dangling) symlink"), Go's `os.O_EXCL`, POSIX open(2) ("If O_CREAT and O_EXCL
are set, open() shall fail if the file exists ... the check ... and the creation ... shall be atomic", and
"If O_EXCL and O_CREAT are set, and path names a symbolic link, open() shall fail with [EEXIST]").

Added to the unsafe C block: `_file_create_new` (the open, EINTR retried: an interrupted open made nothing).
Trusted, as for the other primitives: that the kernel makes the check and the creation one step (POSIX
says so; old NFS before version 3 does not). `tests/dynamic/createnew` (valgrind, `no-leaks`) runs it in a
`mkdtemp` directory: a missing name made with mode 0600, written and closed; the same name again is
`CreateNewExists` and not emptied; a directory and a dangling symlink are `CreateNewExists` and the link's
target is not made; a missing parent is `CreateNewFailed(NotFound)`; a file made `ReadOnly` refuses a write
with `BadDescriptor`. Rejected in `tests/static/reject` (`create-new-fd-left-open`,
`create-new-exists-left-out`, `create-new-mode-past-bits`), with `accept/create-new-use` as the control.

## Positional read at a 64-bit offset (keyword: read-at, bats-lang/file#116)

`file_read_at(f, buf, len, high, low)` is pread(2) (for quire#1194's ring, which reads
`/proc/<pid>/mem`, where the offset is an address of the process): at most `len` bytes of `f` from the
offset `high * 2^31 + low` into `buf[0, k)`, answered by `read_at_outcome(n)`, a linear datatype matched
with `case+`: `ReadAtSome(k)` (`0 < k <= n`; a short read, as read(2)'s, is not the end),
`ReadAtEnd` (a read of no byte: the offset is at or past the end) and `ReadAtFailed(io_error)`, decoded
once by `_io_error` (`BadDescriptor` for a write-only descriptor, `IsADirectory`, and for a descriptor
that cannot seek, `ReadAtFailed`). The position of `f` is not used and not moved. New beside the old:
`file_read`, `file_open`, `fd_copy` and the content reader are unchanged and nothing is deprecated.

**The offset (decided by research; the package had no 64-bit offset).** Every offset and size here is an
`int`: `_file_seek` takes an int, `content_reader_open_range`'s `start` is an int, and a size past an int is
`FileTooLarge`. arith has no 64-bit type (its `word32` is a C `unsigned`, halves in the type), and the
solver is 32-bit, so no statement may name a number past 2^31. So the offset is two halves, each
`{h:nat | h <= 2147483647}` in the type (no runtime check): `high * 2^31 + low`, which covers every
offset below 2^62. The C builds it in a `long long` (never an int) and passes an `off_t`. Why 2^62 and
why halves of 31 bits: an int is signed, so a half of 32 bits does not fit it; the user addresses of
a 64-bit process are below 2^47 (x86-64 4-level paging), 2^56 (5-level, ARMv8 LVA) and so below 2^62,
and `off_t` is non-negative (below 2^63) for pread. A platform whose `off_t` is under 64 bits is refused
at compile time (`_file_off_t_is_64_bits`, an array type of size -1), not read wrongly. POSIX pread(2):
"the file offset is not changed", EINTR is retried here (an interrupted pread read nothing, as for
`_file_create_new`). Rust's `FileExt::read_at(buf, offset: u64)` and Go's `File.ReadAt(b, off int64)` take
the offset whole; here no type holds it, so two halves.

Added to the unsafe C block only: `_file_read_at`. Trusted, as for the other primitives: that the C returns
what pread(2) answers, and that the kernel reads at the offset given. Not tested here: `/proc/<pid>/mem`
itself (Linux only, it needs a process and an address of it, and no test of this package has one);
what is tested is the positional read of regular files, which is the same call. A caller on
`/proc/<pid>/mem` needs the permission ptrace gives (`PermissionDenied`, `ReadAtFailed`), and a read of an
address that is not mapped answers `ReadAtFailed` (EIO, `Unrecognized` or the platform's own).

Tests: `tests/dynamic/readat` (valgrind, `no-leaks`) in a `mkdtemp` directory: a ten-byte file read inside,
across the end, at the end and past it, with a high half (an offset kept in an int, or its high half
dropped, reads the first bytes instead of the end); the position of the descriptor unmoved by positional
reads; a sparse file with bytes at 2^31 - 1, 2^31, 2^32 and 3 * 2^31 + 5 read through their halves (the
one C of the test, `far_make`, writes them: this package has no write at an offset); a write-only
descriptor (`BadDescriptor`) and a directory (`IsADirectory`). Failure classes shown by injection in the pull
request: the high half dropped, shift 32, shift 30, the offset cut to an int, `read` for `pread`, the end
answered as a failure. Rejected in `tests/static/reject` (`read-at-end-left-out`,
`read-at-half-past-bits`, `read-at-count-index-past-buffer`, `read-at-length-past-buffer`), with
`accept/read-at-use` as the control.

## chown (keyword: chown, bats-lang/file#117)

`file_chown(path, path_len, owner, group)` is chown(2) (for quire#1194): it sets the owner and the group of the
file at path, each given as an `id_change` (linear, consumed by the call), which is `KeepId` (what chown(2) writes as `(uid_t)-1`, an id that
stays) or `SetId(u)` with `u:nat | u <= 2147483647` (the range `file_info`'s owner is in). So "keep" is a
constructor and never a number, and a negative or past-int id is a type error (`chown-id-negative`,
`chown-id-past-int`). The C takes a flag for each id, so no `-1` is written anywhere. The answer is
`chown_outcome`, linear, matched with `case+`: `Chowned`, or `ChownFailed(io_error)` decoded once by
`_io_error` (`PermissionDenied` for EPERM, `NotFound` for a missing name or a dangling symlink, ...). A symlink
is followed, as chown(2) does: the file it names changes; `lchown` is not added (no dependent asks for it).
New beside the old: no existing name or type changed, nothing is deprecated. Research: POSIX chown(2) ("If
owner or group is specified as (uid_t)-1 or (gid_t)-1, respectively, the corresponding ID of the file shall not
be changed"; only a process with appropriate privileges may change the owner, and an unprivileged one may set
the group only to its own groups, else EPERM), Rust's `std::os::unix::fs::chown` (`Option<u32>` for each id,
`None` as -1) and Go's `os.Chown` (-1 leaves as is).

Added to the unsafe C block: `_file_chown`. Trusted, as for the other primitives: that the C answers what
chown(2) answered. Tested: `tests/dynamic/chown` (valgrind, `no-leaks`) runs it in a `mkdtemp` directory, as
the superuser or not: keeping both ids and setting the file's own owner are `Chowned` and change nothing; an
owner other than its own is `Chowned` with the owner changed (the superuser) or `ChownFailed(PermissionDenied)`
with the owner as it was (anyone else), each case accepting exactly those two with the state each must leave;
a group other than the caller's is one of the same two (the package reads no group id, so a swap of owner and
group is caught only where the owner check sees it: the superuser's run); a missing name and a dangling symlink are
`ChownFailed(NotFound)`; a symlink to a file is followed. Rejected in `tests/static/reject`
(`chown-outcome-left-out`, `chown-id-negative`, `chown-id-past-int`), with `accept/chown-use` as the control.
