#include "share/atspre_staload.hats"
#use array as A
#use builder as B
#use file as F
#use list as L
#use process as P
#use result as R

(* file_info_ext (keyword: info-ext) on real files in a directory the test
   makes with mkdtemp and removes with file_remove_tree. Every outcome is
   matched with case+. It runs under valgrind (no-leaks): the C path
   buffers must all be freed. Exits 1 on a wrong outcome. *)

fn check (name: string, ok: bool): bool = let
  val () = (if ok then () else println! ("FAIL ", name))
in ok end

datatype kind_seen =
  | Seen_regular | Seen_directory | Seen_symlink | Seen_other
  | Seen_not_found | Seen_failed

datatype birth_seen =
  | Seen_time | Seen_not_reported | Seen_not_on_platform | Seen_before_epoch | Seen_no_birth

(* what one call answered; the inode and the birth seconds as their four limbs *)
typedef seen = @{kind= kind_seen, size= int, mode= int, owner= int,
  i3= int, i2= int, i1= int, i0= int,
  birth= birth_seen, s3= int, s2= int, s1= int, s0= int, nsec= int}

fn nothing_seen (k: kind_seen): seen = @{kind= k, size= 0, mode= 0, owner= 0,
  i3= 0, i2= 0, i1= 0, i0= 0, birth= Seen_no_birth(), s3= 0, s2= 0, s1= 0, s0= 0, nsec= 0}

fn is_kind (a: kind_seen, b: kind_seen): bool =
  case+ a of
  | Seen_regular() => (case+ b of Seen_regular() => true | _ => false)
  | Seen_directory() => (case+ b of Seen_directory() => true | _ => false)
  | Seen_symlink() => (case+ b of Seen_symlink() => true | _ => false)
  | Seen_other() => (case+ b of Seen_other() => true | _ => false)
  | Seen_not_found() => (case+ b of Seen_not_found() => true | _ => false)
  | Seen_failed() => (case+ b of Seen_failed() => true | _ => false)

fn is_birth (a: birth_seen, b: birth_seen): bool =
  case+ a of
  | Seen_time() => (case+ b of Seen_time() => true | _ => false)
  | Seen_not_reported() => (case+ b of Seen_not_reported() => true | _ => false)
  | Seen_not_on_platform() => (case+ b of Seen_not_on_platform() => true | _ => false)
  | Seen_before_epoch() => (case+ b of Seen_before_epoch() => true | _ => false)
  | Seen_no_birth() => (case+ b of Seen_no_birth() => true | _ => false)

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

fn birth_of (b: $F.file_birth): @(birth_seen, int, int, int, int, int) =
  case+ b of
  | ~$F.BirthTime(t, ns) => (case+ t of
      | ~$F.FileU64(a, c, d, e) => @(Seen_time(), a, c, d, e, ns))
  | ~$F.BirthNotReported() => @(Seen_not_reported(), 0, 0, 0, 0, 0)
  | ~$F.BirthNotOnPlatform() => @(Seen_not_on_platform(), 0, 0, 0, 0, 0)
  | ~$F.BirthBeforeEpoch() => @(Seen_before_epoch(), 0, 0, 0, 0, 0)

fn op_ext {n:pos | n < 1048576} (s: string n, n: int n): seen = let
  val p = path_of(s, n)
  val @(fz, b) = $A.freeze<byte>(p)
  val r = (case+ $F.file_info_ext(b, n) of
    | ~$F.FileInfoExt(kind, size, mode, owner, ino, birth) => let
        val k = (case+ kind of
          | $F.RegularFile() => Seen_regular()
          | $F.Directory() => Seen_directory()
          | $F.Symlink() => Seen_symlink()
          | $F.OtherFile() => Seen_other())
        val @(bs, s3, s2, s1, s0, ns) = birth_of(birth)
      in (case+ ino of
        | ~$F.FileU64(i3, i2, i1, i0) => @{kind= k, size= size, mode= mode, owner= owner,
            i3= i3, i2= i2, i1= i1, i0= i0, birth= bs, s3= s3, s2= s2, s1= s1, s0= s0, nsec= ns}) end
    | ~$F.FileInfoExtFailed(e) => (case+ e of
        | $F.NotFound() => nothing_seen(Seen_not_found())
        | _ => nothing_seen(Seen_failed())))
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

(* the old form, to compare *)
fn op_old {n:pos | n < 1048576} (s: string n, n: int n): @(int, int, int) = let
  val p = path_of(s, n)
  val @(fz, b) = $A.freeze<byte>(p)
  val r = (case+ $F.file_info(b, n) of
    | ~$F.FileInfo(_, size, mode, owner) => @(size, mode, owner)
    | ~$F.FileInfoFailed(_) => @(~1, ~1, ~1))
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

fn same_inode (a: seen, b: seen): bool =
  a.i3 = b.i3 && a.i2 = b.i2 && a.i1 = b.i1 && a.i0 = b.i0

fn inode_is_set (a: seen): bool = not(a.i3 = 0 && a.i2 = 0 && a.i1 = 0 && a.i0 = 0)

fn same_birth (a: seen, b: seen): bool =
  a.s3 = b.s3 && a.s2 = b.s2 && a.s1 = b.s1 && a.s0 = b.s0 && a.nsec = b.nsec

(* a is not after b: seconds as limbs, then nanoseconds *)
fn birth_not_after (a: seen, b: seen): bool =
  if a.s3 != b.s3 then a.s3 < b.s3
  else if a.s2 != b.s2 then a.s2 < b.s2
  else if a.s1 != b.s1 then a.s1 < b.s1
  else if a.s0 != b.s0 then a.s0 < b.s0
  else a.nsec <= b.nsec

fn no (b: bool): bool = if b then false else true

fn op_make_file {n:pos | n < 1048576} (s: string n, n: int n): bool = let
  val p = path_of(s, n)
  val content = $A.alloc<byte>(5)
  val @(fz, b) = $A.freeze<byte>(p)
  val @(fc, bc) = $A.freeze<byte>(content)
  val made = (case+ $F.file_open(b, n, $F.WriteOnly(), $F.CreateOrTruncate(), 420) of
    | ~$R.err(_) => false
    | ~$R.ok(f) => let
        val w = $F.file_write(f, bc, 5)
        val ok = (case+ w of ~$R.ok(_) => true | ~$R.err(_) => false)
        val c = (case+ $F.file_close(f) of ~$R.ok(_) => true | ~$R.err(_) => false)
      in ok && c end)
  val () = $A.drop<byte>(fc, bc)
  val () = $A.free<byte>($A.thaw<byte>(fc))
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in made end

fn op_mkdir {n:pos | n < 1048576} (s: string n, n: int n): bool = let
  val p = path_of(s, n)
  val @(fz, b) = $A.freeze<byte>(p)
  val r = (case+ $F.file_make_directories(b, n, 493) of
    | ~$F.DirectoriesCreated(_) => true
    | ~$F.DirectoryExisted() => false
    | ~$F.MakeDirectoriesFailed(_) => false)
  val () = $A.drop<byte>(fz, b)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in r end

fn op_symlink {nt,np:pos | nt < 1048576; np < 1048576}
  (target: string nt, nt: int nt, s: string np, np: int np): bool = let
  val pt = path_of(target, nt)
  val ps = path_of(s, np)
  val @(ft, bt) = $A.freeze<byte>(pt)
  val @(fs, bs) = $A.freeze<byte>(ps)
  val r = (case+ $F.file_symlink(bt, nt, bs, np) of
    | ~$F.SymlinkMade() => true
    | ~$F.SymlinkFailed(_) => false)
  val () = $A.drop<byte>(ft, bt)
  val () = $A.free<byte>($A.thaw<byte>(ft))
  val () = $A.drop<byte>(fs, bs)
  val () = $A.free<byte>($A.thaw<byte>(fs))
in r end

fn op_rename {ns,nd:pos | ns < 1048576; nd < 1048576}
  (source: string ns, ns: int ns, destination: string nd, nd: int nd): bool = let
  val ps = path_of(source, ns)
  val pd = path_of(destination, nd)
  val @(fs, bs) = $A.freeze<byte>(ps)
  val @(fd, bd) = $A.freeze<byte>(pd)
  val r = (case+ $F.file_rename(bs, ns, bd, nd) of
    | ~$F.Renamed() => true
    | ~$F.RenameFailed(_) => false)
  val () = $A.drop<byte>(fs, bs)
  val () = $A.free<byte>($A.thaw<byte>(fs))
  val () = $A.drop<byte>(fd, bd)
  val () = $A.free<byte>($A.thaw<byte>(fd))
in r end


fn arg {sn:nat | sn <= 1024} (s: string sn): $P.arg_entry = let
  var b = $B.create()
  val () = $B.bput(b, s)
  val @(arr, len) = $B.to_arr(b)
in @(arr, len) end

(* sleep(1) for 2 seconds, so a file made after it is born at least a second later *)
fn pause_two_seconds (): bool = let
  val (nul | pa) = $P.path_of_string_proved("sleep")
  val @(fp, bp) = $A.barr_freeze(pa)
  val argv = $L.list_vt_cons(arg("sleep"), $L.list_vt_cons(arg("2"), $L.list_vt_nil()))
  val r = $P.spawn_inherit_env_proved(nul | bp, argv, $P.dev_null(), $P.dev_null(), $P.dev_null())
  val () = $A.cborrow_drop(fp, bp)
  val () = $A.barr_free($A.barr_thaw(fp))
in
  case+ r of
  | ~$R.ok(sp) => let
      val+ ~$P.spawn_pipes_mk(c, i, o, e) = sp
      val () = $P.pipe_end_close(i)
      val () = $P.pipe_end_close(o)
      val () = $P.pipe_end_close(e)
    in (case+ $P.child_wait_outcome(c) of
      | ~$P.child_exited(n) => n = 0
      | ~$P.child_signaled(_) => false
      | ~$P.child_wait_failed(_) => false
      | ~$P.child_wait_unexpected(_) => false) end
  | ~$R.err(_) => false
end

(* seconds from a to b, from the limbs (the seconds are under 2^31 until 2038) *)
fn seconds_between (a: seen, b: seen): int = (b.s1 - a.s1) * 65536 + (b.s0 - a.s0)

fn work (): bool = let
  val made_a = op_make_file("a", 1)
  val a = op_ext("a", 1)
  val a_again = op_ext("a", 1)
  val made_b = op_make_file("b", 1)
  val b = op_ext("b", 1)
  val made_d = op_mkdir("d", 1)
  val d = op_ext("d", 1)
  val linked = op_symlink("a", 1, "ln", 2)
  val ln = op_ext("ln", 2)
  val renamed = op_rename("a", 1, "c", 1)
  val c = op_ext("c", 1)
  val missing = op_ext("nope", 4)
  val paused = pause_two_seconds()
  val made_late = op_make_file("late", 4)
  val late = op_ext("late", 4)
  val old = op_old("a2", 2)
  val old_a = op_old("c", 1)
in
  check("setup", made_a && made_b && made_d && linked && renamed)
  && check("a is a regular file of 5 bytes", is_kind(a.kind, Seen_regular()) && a.size = 5)
  && check("a has an inode", inode_is_set(a))
  && check("the inode is the same on a second call", same_inode(a, a_again))
  && check("two files have two inodes", not(same_inode(a, b)))
  && check("a directory is a Directory with an inode of its own",
       is_kind(d.kind, Seen_directory()) && inode_is_set(d) && not(same_inode(d, a)))
  && check("a symlink is a Symlink with an inode of its own (lstat, not followed)",
       is_kind(ln.kind, Seen_symlink()) && not(same_inode(ln, a)))
  && check("a rename keeps the inode", is_kind(c.kind, Seen_regular()) && same_inode(a, c))
  && check("a missing name is NotFound", is_kind(missing.kind, Seen_not_found()))
  && check("size, mode and owner are file_info's",
       old_a.0 = c.size && old_a.1 = c.mode && old_a.2 = c.owner)
  && check("a missing name is file_info's failure too", old.0 = ~1)
  && check("the birth time is a time (Linux statx, macOS and BSD st_birthtime)", is_birth(a.birth, Seen_time()))
  && check("the birth time is from 2019-12-31 to 2038 (seconds in 65536s: 24075 to 32767)",
       a.s3 = 0 && a.s2 = 0 && a.s1 >= 24075 && a.s1 < 32768)
  && check("a file made later was born no earlier", is_birth(b.birth, Seen_time()) && birth_not_after(a, b))
  && check("a file made 2 seconds later was born 1 to 4 seconds later (the limbs are in order)",
       paused && made_late && is_birth(late.birth, Seen_time()) && seconds_between(a, late) >= 1 && seconds_between(a, late) <= 4)
  && check("a rename keeps the birth time", same_birth(a, c))
end

implement main0 () = let
  val out = $A.alloc<byte>(64)
  val base_name = path_of("/tmp/file115-", 13)
  val @(fp, bp) = $A.freeze<byte>(base_name)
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
  in worked && rootok && check("the temporary directory is removed", removed) end)
in if ok then () else exit(1) end
