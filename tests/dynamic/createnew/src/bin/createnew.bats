#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* The exclusive create (keyword: create-new) on real files in a
   directory the test makes with mkdtemp and removes with remove_tree at
   the end. Every outcome is matched and compared as a constructor, so an
   answer the test does not expect is a failure that names the check. It
   runs under valgrind: the C path buffer and every descriptor made must
   be freed or closed. Exits 1 on a wrong outcome. *)

fn no (b: bool): bool = if b then false else true

fn check (name: string, ok: bool): bool = let
  val () = (if ok then () else println! ("FAIL ", name))
in ok end

(* ---- what an operation answered, as constructors (not numbers) ---- *)

datatype failure =
  | Not_failed
  | Failed_not_found
  | Failed_bad_descriptor
  | Failed_other

datatype shape =
  | Created_new
  | Create_new_exists
  | Create_new_failed

fn same_failure (a: failure, b: failure): bool =
  case+ a of
  | Not_failed() => (case+ b of Not_failed() => true | _ => false)
  | Failed_not_found() => (case+ b of Failed_not_found() => true | _ => false)
  | Failed_bad_descriptor() => (case+ b of Failed_bad_descriptor() => true | _ => false)
  | Failed_other() => (case+ b of Failed_other() => true | _ => false)

fn same_shape (a: shape, b: shape): bool =
  case+ a of
  | Created_new() => (case+ b of Created_new() => true | _ => false)
  | Create_new_exists() => (case+ b of Create_new_exists() => true | _ => false)
  | Create_new_failed() => (case+ b of Create_new_failed() => true | _ => false)

fn failure_name (a: failure): string =
  case+ a of
  | Not_failed() => "Not_failed"
  | Failed_not_found() => "Failed_not_found"
  | Failed_bad_descriptor() => "Failed_bad_descriptor"
  | Failed_other() => "Failed_other"

fn shape_name (a: shape): string =
  case+ a of
  | Created_new() => "Created_new"
  | Create_new_exists() => "Create_new_exists"
  | Create_new_failed() => "Create_new_failed"

fn failure_of (e: $F.io_error): failure =
  case+ e of
  | $F.NotFound() => Failed_not_found()
  | $F.BadDescriptor() => Failed_bad_descriptor()
  | _ => Failed_other()

(* what create_new answered, and, when it made the file, how the write of
   two bytes through the descriptor it gave ended and how its close did *)
typedef answer = @{what= shape, why= failure, wrote= failure, closed= bool}

fn answer_is (a: answer, s: shape, f: failure): bool = let
  val ok = same_shape(a.what, s) && same_failure(a.why, f)
  val () = (if ok then () else println! ("  got ", shape_name(a.what), " ", failure_name(a.why)))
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

(* writes "hi" through f: Not_failed, or why the write failed *)
fn write_two (f: !$F.fd): failure = let
  val @(fz, b) = $A.freeze<byte>(path_of("hi", 2))
  val r = (case+ $F.file_write(f, b, 2) of
    | ~$R.ok(_) => Not_failed()
    | ~$R.err(e) => failure_of(e))
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

fn op_create {n:pos | n < 1048576}
  (s: string n, n: int n, access: $F.access): answer = let
  val p = path_of(s, n)
  val @(fz, b) = $A.freeze<byte>(p)
  val r = (case+ $F.file_create_new(b, n, access, 384) of
    | ~$F.CreatedNew(f) => let
        val wrote = write_two(f)
        val closed = (case+ $F.file_close(f) of ~$R.ok(_) => true | ~$R.err(_) => false)
      in @{what= Created_new(), why= Not_failed(), wrote= wrote, closed= closed} end
    | ~$F.CreateNewExists() =>
        @{what= Create_new_exists(), why= Not_failed(), wrote= Not_failed(), closed= true}
    | ~$F.CreateNewFailed(e) =>
        @{what= Create_new_failed(), why= failure_of(e), wrote= Not_failed(), closed= true})
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

(* the size of the file at s, or -1 when it cannot be had *)
fn op_size {n:pos | n < 1048576} (s: string n, n: int n): int = let
  val @(fz, b) = $A.freeze<byte>(path_of(s, n))
  val r = (case+ $F.file_size(b, n) of ~$R.ok(k) => k | ~$R.err(_) => ~1)
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

(* the permission bits of the file at s, or -1 *)
fn op_mode {n:pos | n < 1048576} (s: string n, n: int n): int = let
  val @(fz, b) = $A.freeze<byte>(path_of(s, n))
  val r = (case+ $F.file_mode(b, n) of ~$R.ok(m) => m | ~$R.err(_) => ~1)
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

(* whether lstat finds nothing at s (a dangling symlink is something) *)
fn op_absent {n:pos | n < 1048576} (s: string n, n: int n): bool = let
  val @(fz, b) = $A.freeze<byte>(path_of(s, n))
  val r = (case+ $F.file_info(b, n) of
    | ~$F.FileInfo(_, _, _, _) => false
    | ~$F.FileInfoFailed(e) => (case+ e of $F.NotFound() => true | _ => false))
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

fn op_symlink {nt,np:pos | nt < 1048576; np < 1048576}
  (target: string nt, nt: int nt, path: string np, np: int np): bool = let
  val @(ft, bt) = $A.freeze<byte>(path_of(target, nt))
  val @(fp, bp) = $A.freeze<byte>(path_of(path, np))
  val r = (case+ $F.file_symlink(bt, nt, bp, np) of
    | ~$F.SymlinkMade() => true
    | ~$F.SymlinkFailed(_) => false)
  val () = $A.drop<byte>(ft, bt)
  val () = $A.free<byte>($A.thaw<byte>(ft))
  val () = $A.drop<byte>(fp, bp)
  val () = $A.free<byte>($A.thaw<byte>(fp))
in r end

(* ---- the cases ---- *)

(* a missing name is made, empty, with the mode asked (0600, which no
   usual umask narrows), and the descriptor writes and closes *)
fn work_made (): bool = let
  val r = op_create("a", 1, $F.ReadWrite())
in
  check("a missing name is CreatedNew", answer_is(r, Created_new(), Not_failed()))
  && check("its descriptor writes", same_failure(r.wrote, Not_failed()))
  && check("its descriptor closes", r.closed)
  && check("it holds the two bytes written", op_size("a", 1) = 2)
  && check("its mode is 0600", op_mode("a", 1) = 384)
end

(* a second create of the same name is CreateNewExists and leaves the file
   as it was (not emptied, not opened) *)
fn work_exists (): bool = let
  val r = op_create("a", 1, $F.ReadWrite())
in
  check("an existing file is CreateNewExists", answer_is(r, Create_new_exists(), Not_failed()))
  && check("the existing file is not emptied", op_size("a", 1) = 2)
end

fn work_directory (): bool =
  check("make d", op_mkdir("d", 1))
  && check("a directory is CreateNewExists",
       answer_is(op_create("d", 1, $F.WriteOnly()), Create_new_exists(), Not_failed()))

(* a dangling symlink is a name: it is CreateNewExists, and its target is
   not made through it *)
fn work_dangling (): bool =
  check("link dangling to gone", op_symlink("gone", 4, "dangling", 8))
  && check("a dangling symlink is CreateNewExists",
       answer_is(op_create("dangling", 8, $F.ReadWrite()), Create_new_exists(), Not_failed()))
  && check("the link's target is not made", op_absent("gone", 4))

fn work_missing_parent (): bool =
  check("a missing parent is CreateNewFailed(NotFound)",
    answer_is(op_create("missing/x", 9, $F.ReadWrite()), Create_new_failed(), Failed_not_found()))
  && check("nothing is made at the missing parent", op_absent("missing", 7))

(* the access asked is the access given: a file made for reading refuses
   a write with BadDescriptor, and stays empty *)
fn work_read_only (): bool = let
  val r = op_create("r", 1, $F.ReadOnly())
in
  check("a file made read-only is CreatedNew", answer_is(r, Created_new(), Not_failed()))
  && check("its descriptor refuses a write: BadDescriptor", same_failure(r.wrote, Failed_bad_descriptor()))
  && check("its descriptor closes", r.closed)
  && check("it is empty", op_size("r", 1) = 0)
end

fn work (): bool =
  work_made() && work_exists() && work_directory() && work_dangling()
  && work_missing_parent() && work_read_only()

(* The temporary directory: a name of the prefix and six more, 18 bytes. *)
implement main0 () = let
  val out = $A.alloc<byte>(64)
  val @(fp, bp) = $A.freeze<byte>(path_of("/tmp/file111-", 13))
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
in if ok then println! ("createnew: all cases pass") else exit(1) end
