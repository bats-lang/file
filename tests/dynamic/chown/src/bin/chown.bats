#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* chown (keyword: chown) on real files in a directory the test makes with
   mkdtemp and removes with remove_tree at the end. Every outcome is
   matched and compared as a constructor. The run may be the superuser's
   or not: a change to an id other than the file's own is Chowned for the
   superuser and ChownFailed(PermissionDenied) for anyone else, and each
   case accepts exactly those two, each with the state it must leave
   (the owner changed, or as it was). It runs under valgrind: the C path
   buffer must be freed. Exits 1 on a wrong outcome. *)

fn check (name: string, ok: bool): bool = let
  val () = (if ok then () else println! ("FAIL ", name))
in ok end

datatype shape =
  | Is_chowned
  | Is_permission_denied
  | Is_not_found
  | Is_other

fn same_shape (a: shape, b: shape): bool =
  case+ a of
  | Is_chowned() => (case+ b of Is_chowned() => true | _ => false)
  | Is_permission_denied() => (case+ b of Is_permission_denied() => true | _ => false)
  | Is_not_found() => (case+ b of Is_not_found() => true | _ => false)
  | Is_other() => (case+ b of Is_other() => true | _ => false)

fn shape_name (a: shape): string =
  case+ a of
  | Is_chowned() => "Is_chowned"
  | Is_permission_denied() => "Is_permission_denied"
  | Is_not_found() => "Is_not_found"
  | Is_other() => "Is_other"

fn is_shape (a: shape, b: shape): bool = let
  val ok = same_shape(a, b)
  val () = (if ok then () else println! ("  got ", shape_name(a)))
in ok end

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

fn op_chown {n:pos | n < 1048576}
  (s: string n, n: int n, owner: $F.id_change, group: $F.id_change): shape = let
  val @(fz, b) = $A.freeze<byte>(path_of(s, n))
  val r = (case+ $F.file_chown(b, n, owner, group) of
    | ~$F.Chowned() => Is_chowned()
    | ~$F.ChownFailed(e) => (case+ e of
        | $F.PermissionDenied() => Is_permission_denied()
        | $F.NotFound() => Is_not_found()
        | _ => Is_other()))
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

(* the owner of the file at s (lstat), or -1 *)
fn op_owner {n:pos | n < 1048576} (s: string n, n: int n): int = let
  val @(fz, b) = $A.freeze<byte>(path_of(s, n))
  val r = (case+ $F.file_info(b, n) of
    | ~$F.FileInfo(_, _, _, o) => o
    | ~$F.FileInfoFailed(_) => ~1)
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

(* the same owner as an id chown takes (0 when it cannot be had or is past
   the range of an id: op_owner is the check of those) *)
fn id_of {o:int} (o: int o): [u:nat | u <= 2147483647] int u =
  if o >= 0 then (if o <= 2147483647 then o else 0) else 0

fn op_owner_id {n:pos | n < 1048576} (s: string n, n: int n): [u:nat | u <= 2147483647] int u = let
  val @(fz, b) = $A.freeze<byte>(path_of(s, n))
  val r: [u:nat | u <= 2147483647] int u = (case+ $F.file_info(b, n) of
    | ~$F.FileInfo(_, _, _, o) => id_of(o)
    | ~$F.FileInfoFailed(_) => 0)
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

fn op_make_file {n:pos | n < 1048576} (s: string n, n: int n): bool = let
  val @(fz, b) = $A.freeze<byte>(path_of(s, n))
  val r = (case+ $F.file_open(b, n, $F.WriteOnly(), $F.CreateOrOpen(), 384) of
    | ~$R.ok(f) => (case+ $F.file_close(f) of ~$R.ok(_) => true | ~$R.err(_) => false)
    | ~$R.err(_) => false)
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

(* an id other than the file's own: the superuser may set it, anyone else
   is PermissionDenied, and then nothing changed *)
fn work_other (own: int): bool = let
  val other = (if own = 12345 then 12346 else 12345)
  val r = op_chown("a", 1, $F.SetId(12345), $F.KeepId())
  val after = op_owner("a", 1)
in
  (if own = 12345 then check("the owner is set to its own 12345", is_shape(r, Is_chowned()) && after = 12345)
   else (case+ r of
     | Is_chowned() => check("the owner is set to 12345", after = 12345)
     | Is_permission_denied() => check("denied: the owner is as it was", after = own)
     | _ => check("chown to another owner is Chowned or PermissionDenied", false)))
end

fn work_cases (): bool = let
  val own = op_owner("a", 1)
in
  check("the file has an owner", op_owner("a", 1) >= 0)
  && check("keeping both is Chowned", is_shape(op_chown("a", 1, $F.KeepId(), $F.KeepId()), Is_chowned()))
  && check("keeping both changes nothing", op_owner("a", 1) = own)
  && check("the file's own owner is Chowned",
       is_shape(op_chown("a", 1, $F.SetId(op_owner_id("a", 1)), $F.KeepId()), Is_chowned()))
  && check("setting its own owner changes nothing", op_owner("a", 1) = own)
  && work_other(own)
  && check("a group other than its own is Chowned or PermissionDenied", (case+ op_chown("a", 1, $F.KeepId(), $F.SetId(12345)) of
       | Is_chowned() => true
       | Is_permission_denied() => true
       | _ => false))
  && check("a missing name is NotFound",
       is_shape(op_chown("missing", 7, $F.KeepId(), $F.KeepId()), Is_not_found()))
  && check("link a to a", op_symlink("a", 1, "ln", 2))
  && check("a link is followed: its file is Chowned",
       is_shape(op_chown("ln", 2, $F.SetId(op_owner_id("a", 1)), $F.KeepId()), Is_chowned()))
  && check("link dangling to gone", op_symlink("gone", 4, "dangling", 8))
  && check("a dangling link is NotFound",
       is_shape(op_chown("dangling", 8, $F.KeepId(), $F.KeepId()), Is_not_found()))
end

fn work (): bool = check("make a", op_make_file("a", 1)) && work_cases()

implement main0 () = let
  val out = $A.alloc<byte>(64)
  val @(fp, bp) = $A.freeze<byte>(path_of("/tmp/file117-", 13))
  val made = (case+ $F.file_make_temp_directory(bp, 13, out, 64) of
    | ~$F.TempDirectoryMade() => true
    | ~$F.TempDirectoryFailed(_) => false)
  val () = $A.drop<byte>(fp, bp)
  val () = $A.free<byte>($A.thaw<byte>(fp))
  val ok = (if made then let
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
  end else let val () = $A.free<byte>(out) in check("make_temp_directory", false) end)
in if ok then println! ("chown: all cases pass") else exit(1) end
