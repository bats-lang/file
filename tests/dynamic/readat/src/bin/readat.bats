#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* The positional read (keyword: read-at) on real files in a directory the
   test makes with mkdtemp and removes with remove_tree at the end. Every
   outcome is a constructor, matched and compared as one, so an answer the
   test does not expect is a failure that names the check. It runs under
   valgrind: the C path buffers and every descriptor must be freed or
   closed. Exits 1 on a wrong outcome.

   The one C of this test, far_make, makes a sparse file with bytes at
   offsets past 2^31 and 2^32: this package has no write at an offset, and
   a 64-bit offset cannot be had from an int. *)

$UNSAFE begin
%{
#include <fcntl.h>
#include <unistd.h>
/* A (65 'A') at 2^31 - 1, B at 2^31, Z at 2^32, XY at 3 * 2^31 + 5: the
   offsets the halves (0, 2147483647), (1, 0), (2, 0) and (3, 5) name. */
static int far_make (const char *path) {
  int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
  int ok;
  if (fd < 0) return -1;
  ok = pwrite(fd, "A", 1, (off_t)2147483647LL) == 1
    && pwrite(fd, "B", 1, (off_t)2147483648LL) == 1
    && pwrite(fd, "Z", 1, (off_t)4294967296LL) == 1
    && pwrite(fd, "XY", 2, (off_t)6442450949LL) == 2;
  return close(fd) == 0 && ok ? 0 : -1;
}
%}

extern fun far_make (path: string): int = "mac#"
end

fn no (b: bool): bool = if b then false else true

fn check (name: string, ok: bool): bool = let
  val () = (if ok then () else println! ("FAIL ", name))
in ok end

(* ---- what an operation answered, as constructors (not numbers) ---- *)

datatype failure =
  | Not_failed
  | Failed_bad_descriptor
  | Failed_is_a_directory
  | Failed_other

datatype shape =
  | Read_some
  | Read_end
  | Read_failed

fn same_failure (a: failure, b: failure): bool =
  case+ a of
  | Not_failed() => (case+ b of Not_failed() => true | _ => false)
  | Failed_bad_descriptor() => (case+ b of Failed_bad_descriptor() => true | _ => false)
  | Failed_is_a_directory() => (case+ b of Failed_is_a_directory() => true | _ => false)
  | Failed_other() => (case+ b of Failed_other() => true | _ => false)

fn same_shape (a: shape, b: shape): bool =
  case+ a of
  | Read_some() => (case+ b of Read_some() => true | _ => false)
  | Read_end() => (case+ b of Read_end() => true | _ => false)
  | Read_failed() => (case+ b of Read_failed() => true | _ => false)

fn failure_name (a: failure): string =
  case+ a of
  | Not_failed() => "Not_failed"
  | Failed_bad_descriptor() => "Failed_bad_descriptor"
  | Failed_is_a_directory() => "Failed_is_a_directory"
  | Failed_other() => "Failed_other"

fn shape_name (a: shape): string =
  case+ a of
  | Read_some() => "Read_some"
  | Read_end() => "Read_end"
  | Read_failed() => "Read_failed"

fn failure_of (e: $F.io_error): failure =
  case+ e of
  | $F.BadDescriptor() => Failed_bad_descriptor()
  | $F.IsADirectory() => Failed_is_a_directory()
  | _ => Failed_other()

(* what a read answered: the count and the first two bytes of the buffer
   (-1 where no byte was read) *)
typedef answer = @{what= shape, why= failure, k= int, b0= int, b1= int}

fn answer_is (a: answer, s: shape, f: failure): bool = let
  val ok = same_shape(a.what, s) && same_failure(a.why, f)
  val () = (if ok then () else println! ("  got ", shape_name(a.what), " ", failure_name(a.why)))
in ok end

(* the answer is k bytes that begin with b0 and b1 *)
fn some_is (a: answer, k: int, b0: int, b1: int): bool = let
  val ok = same_shape(a.what, Read_some()) && a.k = k && a.b0 = b0 && a.b1 = b1
  val () = (if ok then () else
    println! ("  got ", shape_name(a.what), " k=", a.k, " b0=", a.b0, " b1=", a.b1))
in ok end

(* ---- paths from literals ---- *)

fun fill_text {l:agz}{n:pos}{i:nat | i <= n} .<n - i>.
  (a: !$A.arr(byte, l, n), t: $A.text(n), i: int i, n: int n): void =
  if i >= n then ()
  else let
    val () = $A.set<byte>(a, i, $A.text_get(t, i))
  in fill_text(a, t, i + 1, n) end

fn path_of {n:pos | n <= 1048576} (s: string n, n: int n): [l:agz] $A.arr(byte, l, n) = let
  val a = $A.alloc<byte>(n)
  val () = fill_text(a, $A.text_lit(s), 0, n)
in a end

(* ---- the operations ---- *)

fn buf_of {n:pos | n <= 8} (n: int n): [l:agz] $A.arr(byte, l, n) = $A.alloc<byte>(n)

(* the answer of one read_at of len bytes at the offset high * 2^31 + low
   of f (the types hold the halves under 2^31) *)
fn first_byte {l:agz}{n:pos} (a: !$A.arr(byte, l, n)): int = byte2int0($A.get<byte>(a, 0))

fn second_byte {l:agz}{n:pos} (a: !$A.arr(byte, l, n), len: int n): int =
  if len >= 2 then byte2int0($A.get<byte>(a, 1)) else ~1

fn answer_of {l:agz}{n:pos} (r: $F.read_at_outcome(n), buf: !$A.arr(byte, l, n), len: int n): answer =
  case+ r of
  | ~$F.ReadAtSome(k) => @{what= Read_some(), why= Not_failed(), k= k,
      b0= first_byte(buf), b1= (if k >= 2 then second_byte(buf, len) else ~1)}
  | ~$F.ReadAtEnd() =>
      @{what= Read_end(), why= Not_failed(), k= 0, b0= ~1, b1= ~1}
  | ~$F.ReadAtFailed(e) =>
      @{what= Read_failed(), why= failure_of(e), k= 0, b0= ~1, b1= ~1}

fn read_at_of {n:pos | n <= 8}{high,low:nat | high <= 2147483647; low <= 2147483647}
  (f: !$F.fd, len: int n, high: int high, low: int low): answer = let
  val buf = buf_of(len)
  val r = $F.file_read_at(f, buf, len, high, low)
  val a = answer_of(r, buf, len)
  val () = $A.free<byte>(buf)
in a end

(* opens the existing file at s for access, reads once, closes; the
   answer of the open when it failed *)
fn op_read {n:pos | n < 1048576}{len:pos | len <= 8}{high,low:nat | high <= 2147483647; low <= 2147483647}
  (s: string n, n: int n, access: $F.access, len: int len, high: int high, low: int low): answer = let
  val @(fz, b) = $A.freeze<byte>(path_of(s, n))
  val r = (case+ $F.file_open(b, n, access, $F.OpenExisting(), 384) of
    | ~$R.ok(f) => let
        val a = read_at_of(f, len, high, low)
        val () = (case+ $F.file_close(f) of ~$R.ok(_) => () | ~$R.err(_) => ())
      in a end
    | ~$R.err(e) => @{what= Read_failed(), why= failure_of(e), k= 0, b0= ~1, b1= ~1})
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

fn op_mkdir {n:pos | n < 1048576} (s: string n, n: int n): bool = let
  val @(fz, b) = $A.freeze<byte>(path_of(s, n))
  val r = (case+ $F.file_make_directories(b, n, 493) of
    | ~$F.DirectoriesCreated(_) => true
    | ~$F.DirectoryExisted() => false
    | ~$F.MakeDirectoriesFailed(_) => false)
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

(* writes the ten bytes "0123456789" to the file at s *)
fn op_make_digits {n:pos | n < 1048576} (s: string n, n: int n): bool = let
  val @(fz, b) = $A.freeze<byte>(path_of(s, n))
  val r = (case+ $F.file_open(b, n, $F.WriteOnly(), $F.CreateOrTruncate(), 384) of
    | ~$R.ok(f) => let
        val @(fd, bd) = $A.freeze<byte>(path_of("0123456789", 10))
        val w = (case+ $F.file_write(f, bd, 10) of ~$R.ok(_) => true | ~$R.err(_) => false)
        val () = $A.drop<byte>(fd, bd)
        val () = $A.free<byte>($A.thaw<byte>(fd))
        val c = (case+ $F.file_close(f) of ~$R.ok(_) => true | ~$R.err(_) => false)
      in w && c end
    | ~$R.err(_) => false)
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

(* ---- the cases ---- *)

fn c (ch: char): int = char2int0(ch)

(* a regular file of ten bytes: reads inside, across the end, at the end
   and past it; the last two with a high half, which an offset kept in an
   int would lose *)
fn work_regular (): bool =
  check("make digits", op_make_digits("digits", 6))
  && check("read 4 at 0: 0123",
       some_is(op_read("digits", 6, $F.ReadOnly(), 4, 0, 0), 4, c('0'), c('1')))
  && check("read 4 at 6: 6789",
       some_is(op_read("digits", 6, $F.ReadOnly(), 4, 0, 6), 4, c('6'), c('7')))
  && check("read 8 at 6: the 4 bytes there are, no more",
       some_is(op_read("digits", 6, $F.ReadOnly(), 8, 0, 6), 4, c('6'), c('7')))
  && check("read at 9: the last byte",
       some_is(op_read("digits", 6, $F.ReadOnly(), 1, 0, 9), 1, c('9'), ~1))
  && check("read at 10 (the end) is ReadAtEnd",
       answer_is(op_read("digits", 6, $F.ReadOnly(), 4, 0, 10), Read_end(), Not_failed()))
  && check("read at 100 (past the end) is ReadAtEnd",
       answer_is(op_read("digits", 6, $F.ReadOnly(), 4, 0, 100), Read_end(), Not_failed()))
  && check("read at 2^31 (high 1) is ReadAtEnd, not the file's first bytes",
       answer_is(op_read("digits", 6, $F.ReadOnly(), 4, 1, 0), Read_end(), Not_failed()))
  && check("read at 2^32 + 3 (high 2, low 3) is ReadAtEnd, not byte 3",
       answer_is(op_read("digits", 6, $F.ReadOnly(), 4, 2, 3), Read_end(), Not_failed()))

(* the position of the descriptor is not used and not moved: a plain read
   after reads at other offsets starts at byte 0 *)
fn read_plain_two (): answer = let
  val @(fz, b) = $A.freeze<byte>(path_of("digits", 6))
  val r = (case+ $F.file_open(b, 6, $F.ReadOnly(), $F.OpenExisting(), 384) of
    | ~$R.ok(f) => let
        val _ = read_at_of(f, 4, 0, 6)
        val _ = read_at_of(f, 4, 0, 2)
        val buf = buf_of(2)
        val k = (case+ $F.file_read(f, buf, 2) of
          | ~$R.ok(k) => k
          | ~$R.err(_) => ~1): int
        val a = @{what= (if k >= 0 then Read_some() else Read_failed()), why= Not_failed(), k= k,
          b0= first_byte(buf), b1= second_byte(buf, 2)}: answer
        val () = $A.free<byte>(buf)
        val () = (case+ $F.file_close(f) of ~$R.ok(_) => () | ~$R.err(_) => ())
      in a end
    | ~$R.err(e) => @{what= Read_failed(), why= failure_of(e), k= 0, b0= ~1, b1= ~1})
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

fn work_position (): bool =
  check("a plain read after positional reads starts at 0",
    some_is(read_plain_two(), 2, c('0'), c('1')))

(* a sparse file with bytes past 2^31 and 2^32: the offset is 64 bits *)
fn work_far (): bool =
  check("make the sparse file", far_make("far") = 0)
  && check("read 2 at (0, 2^31 - 1): AB, across 2^31",
       some_is(op_read("far", 3, $F.ReadOnly(), 2, 0, 2147483647), 2, c('A'), c('B')))
  && check("read 1 at (1, 0) = 2^31: B",
       some_is(op_read("far", 3, $F.ReadOnly(), 1, 1, 0), 1, c('B'), ~1))
  && check("read 1 at (2, 0) = 2^32: Z",
       some_is(op_read("far", 3, $F.ReadOnly(), 1, 2, 0), 1, c('Z'), ~1))
  && check("read 2 at (3, 5) = 3 * 2^31 + 5: XY",
       some_is(op_read("far", 3, $F.ReadOnly(), 2, 3, 5), 2, c('X'), c('Y')))
  && check("read 1 at (2, 1) = 2^32 + 1: a hole, a zero byte",
       some_is(op_read("far", 3, $F.ReadOnly(), 1, 2, 1), 1, 0, ~1))
  && check("read at (3, 7) = past the last byte is ReadAtEnd",
       answer_is(op_read("far", 3, $F.ReadOnly(), 1, 3, 7), Read_end(), Not_failed()))

(* the failures, each as its own constructor of io_error *)
fn work_failures (): bool =
  check("a write-only descriptor is ReadAtFailed(BadDescriptor)",
    answer_is(op_read("digits", 6, $F.WriteOnly(), 4, 0, 0), Read_failed(), Failed_bad_descriptor()))
  && check("make d", op_mkdir("d", 1))
  && check("a directory is ReadAtFailed(IsADirectory)",
       answer_is(op_read("d", 1, $F.ReadOnly(), 4, 0, 0), Read_failed(), Failed_is_a_directory()))

fn work (): bool =
  work_regular() && work_position() && work_far() && work_failures()

(* The temporary directory: a name of the prefix and six more, 19 bytes. *)
implement main0 () = let
  val out = $A.alloc<byte>(64)
  val @(fp, bp) = $A.freeze<byte>(path_of("/tmp/file116-", 13))
  val made = (case+ $F.file_make_temp_directory(bp, 13, out, 64) of
    | ~$F.TempDirectoryMade() => true
    | ~$F.TempDirectoryFailed(_) => false)
  val () = $A.drop<byte>(fp, bp)
  val () = $A.free<byte>($A.thaw<byte>(fp))
  val ok = (if no(made) then let val () = $A.free<byte>(out) in check("make_temp_directory", false) end else let
    val @(fo, bo) = $A.freeze<byte>(out)
    val @(name, rest) = $A.borrow_split<byte>(fo, bo, 19)
    val entered = (case+ $F.file_chdir(name, 19) of ~$R.ok(_) => true | ~$R.err(_) => false)
    val worked = (if entered then work() else check("enter the temporary directory", false))
    val rootok = (let
      val @(fr, br) = $A.freeze<byte>(path_of("/", 1))
      val r = (case+ $F.file_chdir(br, 1) of ~$R.ok(_) => true | ~$R.err(_) => false)
      val () = $A.drop<byte>(fr, br)
      val () = $A.free<byte>($A.thaw<byte>(fr))
    in r end)
    val removed = (case+ $F.file_remove_tree(name, 19) of
      | ~$F.TreeRemoved(c) => c >= 1
      | ~$F.TreeAbsent() => false
      | ~$F.TreeRefused(_) => false
      | ~$F.TreeFailed(_) => false
      | ~$F.TreeLeftMounts(_, _) => false
      | ~$F.TreeLeftSome(_, _, _, _) => false)
    val () = $A.drop<byte>(fo, $A.borrow_join<byte>(fo, name, rest))
    val () = $A.free<byte>($A.thaw<byte>(fo))
  in
    worked && rootok && check("the temporary directory is removed", removed)
  end)
in if ok then println! ("readat: all cases pass") else exit(1) end
