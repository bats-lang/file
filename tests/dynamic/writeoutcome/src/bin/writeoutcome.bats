#include "share/atspre_staload.hats"
#use array as A
#use arith as AR
#use file as F
#use result as R
#use str as S

(* write-outcome (#60): each write answers a write_outcome, and each
   constructor is reached: FullWrite on a healthy file, EmptyWrite for a
   zero-length request and an empty buffer, FailedWrite(BadDescriptor) on a
   read-only descriptor, FailedWrite(StorageFull) on /dev/full (where it
   exists), and PartialWrite then FailedWrite(FileTooLarge) past the file
   size limit, which run.sh sets from this test's ulimit-f file (SIGXFSZ
   ignored, so a write past it fails with EFBIG). The count forms kept
   beside them (removal: #121) are called too. *)

(* What a write answered, with its counts *)
datavtype seen =
  | Full of (int)
  | Partial of (int, int)
  | Empty
  | Failed of ($F.io_error)

(* What a case wants: all of n, some of n, none, a failure of this kind *)
datavtype want =
  | WantFull of (int)
  | WantPartial of (int)
  | WantEmpty
  | WantFailed of ($F.io_error)

fn seen_of {n:int} (o: $F.write_outcome(n)): seen =
  case+ o of
  | ~$F.FullWrite(n) => Full(n)
  | ~$F.PartialWrite(w, n) => Partial(w, n)
  | ~$F.EmptyWrite() => Empty()
  | ~$F.FailedWrite(e) => Failed(e)

fn same_error (a: $F.io_error, b: $F.io_error): bool =
  $F.io_error_text(a) = $F.io_error_text(b)

(* Whether s is what the case wants, printed; and the count PartialWrite
   gave (0 for the others) *)
fn judge (name: string, s: seen, w: want): @(bool, int) = let
  val @(ok, k) = (case+ s of
    | ~Full(n) => let
        val () = print! ("full ", n)
      in (case+ w of ~WantFull(m) => @(m = n, 0) | ~WantPartial(_) => @(false, 0) | ~WantEmpty() => @(false, 0) | ~WantFailed(_) => @(false, 0)) end
    | ~Partial(got, n) => let
        val () = print! ("partial ", got, " of ", n)
      in (case+ w of ~WantFull(_) => @(false, 0) | ~WantPartial(m) => @(m = n, got) | ~WantEmpty() => @(false, 0) | ~WantFailed(_) => @(false, 0)) end
    | ~Empty() => let
        val () = print! ("empty")
      in (case+ w of ~WantFull(_) => @(false, 0) | ~WantPartial(_) => @(false, 0) | ~WantEmpty() => @(true, 0) | ~WantFailed(_) => @(false, 0)) end
    | ~Failed(e) => let
        val () = print! ("failed: ", $F.io_error_text(e))
      in (case+ w of ~WantFull(_) => @(false, 0) | ~WantPartial(_) => @(false, 0) | ~WantEmpty() => @(false, 0) | ~WantFailed(f) => @(same_error(e, f), 0)) end): @(bool, int)
  val () = (if ok then println! (" <- ", name, ": ok") else println! (" <- ", name, ": FAIL"))
in @(ok, k) end

fn check (name: string, s: seen, w: want): bool = let
  val @(ok, _) = judge(name, s, w)
in ok end

(* /tmp/bats_wo_<c>.out *)
fn temp_path (c: char): [l:agz] $A.arr(byte, l, 19) = let
  var p = @[char][19]('/', 't', 'm', 'p', '/', 'b', 'a', 't', 's', '_', 'w', 'o', '_', c, '.', 'o', 'u', 't', '\000')
in $S.from_char_array(p, 19) end

fun fill {l:agz}{n:pos}{i:nat | i <= n} .<n - i>.
  (a: !$A.arr(byte, l, n), n: int n, i: int i): void =
  if i >= n then ()
  else let val () = $A.set<byte>(a, i, $A.int2byte($AR.low_byte(i))) in fill(a, n, i + 1) end

(* A writable descriptor of a fresh file, or of the file as it is *)
fn open_path {l:agz} (p: !$A.borrow(byte, l, 19), access: $F.access, opening: $F.opening)
  : $R.result($F.fd, $F.io_error) = $F.file_open(p, 19, access, opening, 420)

fn size_of {l:agz} (p: !$A.borrow(byte, l, 19)): [s:int] int s =
  case+ $F.file_size(p, 19) of
  | ~$R.ok(s) => s
  | ~$R.err(_) => ~1

fn close_fd (fd: $F.fd): void = $R.discard<int><$F.io_error>($F.file_close(fd))

(* Whether the n bytes of the file at p are the pattern up to `from`,
   and then the pattern again from `base`: what the writes put there, in
   order *)
fun pattern_at {l:agz}{n:pos}{i:nat | i <= n} .<n - i>.
  (a: !$A.arr(byte, l, n), n: int n, from: int, base: int, i: int i): bool =
  if i >= n then true
  else let
    val want = (if i < from then $AR.low_byte(i) else $AR.low_byte(i - from + base)): int
  in
    if byte2int0($A.get<byte>(a, i)) = want then pattern_at(a, n, from, base, i + 1) else false
  end

fn read_all {la:agz}{n:pos} (fd: !$F.fd, a: !$A.arr(byte, la, n), n: int n): bool =
  case+ $F.file_read(fd, a, n) of
  | ~$R.ok(k) => k = n
  | ~$R.err(_) => false

fn holds_pattern {l:agz}{n:pos | n <= 1048576} (p: !$A.borrow(byte, l, 19), n: int n, from: int, base: int): bool =
  case+ open_path(p, $F.ReadOnly(), $F.OpenExisting()) of
  | ~$R.ok(fd) => let
      val a = $A.alloc<byte>(n)
      val got = read_all(fd, a, n)
      val same = pattern_at(a, n, from, base, 0)
      val ok = got && same
      val () = $A.free<byte>(a)
      val () = close_fd(fd)
    in ok end
  | ~$R.err(_) => false


(* n bytes of a pattern, written once to fd with file_write_outcome *)
fn write_pattern {n:pos | n <= 1048576} (fd: !$F.fd, n: int n): seen = let
  val a = $A.alloc<byte>(n)
  val () = fill(a, n, 0)
  val @(fz, bv) = $A.freeze<byte>(a)
  val s = seen_of($F.file_write_outcome(fd, bv, n))
  val () = $A.drop<byte>(fz, bv)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in s end

(* n bytes of a pattern, given once to w with buf_write_outcome *)
fn buffer_pattern {n:pos | n <= 1048576} (w: !$F.buf_writer, n: int n): seen = let
  val a = $A.alloc<byte>(n)
  val () = fill(a, n, 0)
  val @(fz, bv) = $A.freeze<byte>(a)
  val s = seen_of($F.buf_write_outcome(w, bv, n))
  val () = $A.drop<byte>(fz, bv)
  val () = $A.free<byte>($A.thaw<byte>(fz))
in s end

(* A zero-length request: the empty left part of a split borrow *)
fn write_nothing (fd: !$F.fd): seen = let
  val a = $A.alloc<byte>(4)
  val @(fz, bv) = $A.freeze<byte>(a)
  val @(left, right) = $A.borrow_split<byte>(fz, bv, 0)
  val s = seen_of($F.file_write_outcome(fd, left, 0))
  val () = $A.drop<byte>(fz, $A.borrow_join<byte>(fz, left, right))
  val () = $A.free<byte>($A.thaw<byte>(fz))
in s end

(* byte writes until n are done or one is not FullWrite(1): that one, or Full(n) *)
fun bytes_until {i,n:nat | i <= n} .<n - i>. (w: !$F.buf_writer, i: int i, n: int n): seen =
  if i >= n then Full(n)
  else (case+ $F.buf_write_byte_outcome(w, 65) of
    | ~$F.FullWrite(_) => bytes_until(w, i + 1, n)
    | ~$F.PartialWrite(got, m) => Partial(got, m)
    | ~$F.EmptyWrite() => Empty()
    | ~$F.FailedWrite(e) => Failed(e))

fn closed_text (o: $F.close_outcome): string =
  case+ o of
  | ~$F.Closed() => "closed"
  | ~$F.FlushFailed(e) => $F.io_error_text(e)
  | ~$F.CloseFailed(_) => "close failed"
  | ~$F.FlushAndCloseFailed(_, _) => "flush and close failed"

fn unbuffered (): bool = let
  val pa = temp_path('a')
  val @(fa, ba) = $A.freeze<byte>(pa)
  val ok = (case+ open_path(ba, $F.WriteOnly(), $F.CreateOrTruncate()) of
    | ~$R.ok(fd) => let
        val s1 = write_pattern(fd, 10)
        val r1 = check("file_write_outcome, 10 bytes", s1, WantFull(10))
        val s2 = write_nothing(fd)
        val r2 = check("file_write_outcome, zero-length request", s2, WantEmpty())
        val () = close_fd(fd)
        val r3 = (size_of(ba) = 10)
        val () = (if r3 then () else println! ("FAIL file_write_outcome: the file does not hold 10 bytes"))
      in r1 && r2 && r3 end
    | ~$R.err(_) => false): bool
  val ok2 = (case+ open_path(ba, $F.ReadOnly(), $F.OpenExisting()) of
    | ~$R.ok(fd) => let
        val s = write_pattern(fd, 10)
        val r = check("file_write_outcome, read-only descriptor", s, WantFailed($F.BadDescriptor()))
        val () = close_fd(fd)
      in r end
    | ~$R.err(_) => false): bool
  (* the count form, kept (removal: #121) *)
  val ok3 = (case+ open_path(ba, $F.WriteOnly(), $F.CreateOrTruncate()) of
    | ~$R.ok(fd) => let
        val a = $A.alloc<byte>(3)
        val @(fz, bv) = $A.freeze<byte>(a)
        val r = (case+ $F.file_write(fd, bv, 3) of | ~$R.ok(k) => k = 3 | ~$R.err(_) => false): bool
        val () = $A.drop<byte>(fz, bv)
        val () = $A.free<byte>($A.thaw<byte>(fz))
        val () = close_fd(fd)
        val () = (if r then println! ("ok   file_write, the old form: 3") else println! ("FAIL file_write, the old form"))
      in r end
    | ~$R.err(_) => false): bool
  (* past the size limit: some bytes, then EFBIG *)
  val pb = temp_path('b')
  val @(fb, bb) = $A.freeze<byte>(pb)
  val ok4 = (case+ open_path(bb, $F.WriteOnly(), $F.CreateOrTruncate()) of
    | ~$R.ok(fd) => let
        val s1 = write_pattern(fd, 65536)
        val @(r1, w) = judge("file_write_outcome, past the size limit", s1, WantPartial(65536))
        val s2 = write_pattern(fd, 65536)
        val r2 = check("file_write_outcome, at the size limit", s2, WantFailed($F.FileTooLarge()))
        val () = close_fd(fd)
        val r3 = (size_of(bb) = w)
        val () = (if r3 then () else println! ("FAIL file_write_outcome: the file does not hold the bytes PartialWrite counts"))
      in r1 && r2 && r3 end
    | ~$R.err(_) => false): bool
  val () = $A.drop<byte>(fb, bb)
  val () = $A.free<byte>($A.thaw<byte>(fb))
  val () = $A.drop<byte>(fa, ba)
  val () = $A.free<byte>($A.thaw<byte>(fa))
  (* a device that is always full, where there is one (Linux, FreeBSD) *)
  var d = @[char][10]('/', 'd', 'e', 'v', '/', 'f', 'u', 'l', 'l', '\000')
  val @(fd_, bd) = $A.freeze<byte>($S.from_char_array(d, 10))
  val ok5 = (if ~$F.file_exists(bd, 10) then (println! ("SKIP /dev/full: none here"); true)
    else (case+ $F.file_open(bd, 10, $F.WriteOnly(), $F.OpenExisting(), 0) of
      | ~$R.ok(fd) => let
          val s = write_pattern(fd, 10)
          val r = check("file_write_outcome, /dev/full", s, WantFailed($F.StorageFull()))
          val () = close_fd(fd)
        in r end
      | ~$R.err(_) => false)): bool
  val () = $A.drop<byte>(fd_, bd)
  val () = $A.free<byte>($A.thaw<byte>(fd_))
in ok && ok2 && ok3 && ok4 && ok5 end

fn buffered (): bool = let
  val pc = temp_path('c')
  val @(fc, bc) = $A.freeze<byte>(pc)
  val ok = (case+ open_path(bc, $F.WriteOnly(), $F.CreateOrTruncate()) of
    | ~$R.ok(fd) => let
        val w = $F.buf_writer_create(fd)
        val s1 = seen_of($F.buf_write_byte_outcome(w, 7))
        val r1 = check("buf_write_byte_outcome", s1, WantFull(1))
        val s2 = seen_of($F.buf_flush_outcome(w))
        val r2 = check("buf_flush_outcome, 1 pending", s2, WantFull(1))
        val s3 = seen_of($F.buf_flush_outcome(w))
        val r3 = check("buf_flush_outcome, none pending", s3, WantEmpty())
        val s4 = buffer_pattern(w, 5000)
        val r4 = check("buf_write_outcome, 5000 bytes", s4, WantFull(5000))
        (* the count forms, kept (removal: #121) *)
        val o1 = (case+ $F.buf_write_byte(w, 8) of | ~$R.ok(_) => true | ~$R.err(_) => false): bool
        val a = $A.alloc<byte>(2)
        val @(fz, bv) = $A.freeze<byte>(a)
        val o2 = (case+ $F.buf_write(w, bv, 2) of | ~$R.ok(k) => k = 2 | ~$R.err(_) => false): bool
        val () = $A.drop<byte>(fz, bv)
        val () = $A.free<byte>($A.thaw<byte>(fz))
        val o3 = (case+ $F.buf_flush(w) of | ~$R.ok(_) => true | ~$R.err(_) => false): bool
        val () = (if o1 && o2 && o3 then println! ("ok   buf_write_byte, buf_write, buf_flush, the old forms")
          else println! ("FAIL buf_write_byte, buf_write, buf_flush, the old forms"))
        val c = closed_text($F.buf_writer_close_checked(w))
        val r5 = (c = "closed") && (size_of(bc) = 5004)
        val () = (if r5 then () else println! ("FAIL buffered: the file does not hold 5004 bytes, or ", c))
      in r1 && r2 && r3 && r4 && o1 && o2 && o3 && r5 end
    | ~$R.err(_) => false): bool
  (* a read-only descriptor: the byte that fills the buffer is not taken *)
  val ok2 = (case+ open_path(bc, $F.ReadOnly(), $F.OpenExisting()) of
    | ~$R.ok(fd) => let
        val w = $F.buf_writer_create(fd)
        val s1 = bytes_until(w, 0, 4096)
        val r1 = check("buf_write_byte_outcome, the 4096th byte, read-only", s1, WantFailed($F.BadDescriptor()))
        val s2 = seen_of($F.buf_flush_outcome(w))
        val r2 = check("buf_flush_outcome, read-only", s2, WantFailed($F.BadDescriptor()))
        val s3 = buffer_pattern(w, 100)
        val r3 = check("buf_write_outcome, a full buffer, read-only", s3, WantFailed($F.BadDescriptor()))
        val c = closed_text($F.buf_writer_close_checked(w))
        val r4 = (c = $F.io_error_text($F.BadDescriptor()))
        val () = (if r4 then () else println! ("FAIL buffered, read-only close: ", c))
      in r1 && r2 && r3 && r4 end
    | ~$R.err(_) => false): bool
  val () = $A.drop<byte>(fc, bc)
  val () = $A.free<byte>($A.thaw<byte>(fc))
  (* past the size limit: what was taken is in the file or still pending.
     100 bytes written first put the writer's blocks off the limit (a
     multiple of 4096), so the block that reaches it goes in part and the
     rest stays pending: the flush after it fails with what is pending. *)
  val pd = temp_path('d')
  val @(fdd, bd) = $A.freeze<byte>(pd)
  val ok3 = (case+ open_path(bd, $F.WriteOnly(), $F.CreateOrTruncate()) of
    | ~$R.ok(fd) => let
        val s0 = write_pattern(fd, 100)
        val r0 = check("file_write_outcome, 100 bytes before the writer", s0, WantFull(100))
        val w = $F.buf_writer_create(fd)
        val s1 = buffer_pattern(w, 65536)
        val @(r1, k) = judge("buf_write_outcome, past the size limit", s1, WantPartial(65536))
        val s2 = seen_of($F.buf_flush_outcome(w))
        val r2 = check("buf_flush_outcome, past the size limit", s2, WantFailed($F.FileTooLarge()))
        val c = closed_text($F.buf_writer_close_checked(w))
        val held = size_of(bd) - 100
        val total = size_of(bd)
        val content = (if total <= 0 then false else if total > 65536 then false
          else holds_pattern(bd, total, 100, 0)): bool
        val r3 = held > 0 && held < k && k - held < 4096 && c = $F.io_error_text($F.FileTooLarge()) && content
        val () = (if r3 then () else println! ("FAIL buffered past the limit: file ", held, ", taken ", k, ", ", c))
      in r0 && r1 && r2 && r3 end
    | ~$R.err(_) => false): bool
  val () = $A.drop<byte>(fdd, bd)
  val () = $A.free<byte>($A.thaw<byte>(fdd))
  (* the bytes a partial write leaves pending reach the file once a write
     goes again: a writer that appends, past the limit, and then the file
     emptied by another open, so the end is under the limit again *)
  val pe = temp_path('e')
  val @(fe, be) = $A.freeze<byte>(pe)
  val ok4 = (case+ open_path(be, $F.WriteOnly(), $F.CreateOrTruncate()) of
    | ~$R.ok(first) => let
        val () = close_fd(first)
      in
        case+ open_path(be, $F.WriteOnly(), $F.AppendExisting()) of
        | ~$R.ok(fd) => let
            val s0 = write_pattern(fd, 100)
            val r0 = check("file_write_outcome, 100 bytes before the appending writer", s0, WantFull(100))
            val w = $F.buf_writer_create(fd)
            val s1 = buffer_pattern(w, 65536)
            val @(r1, k) = judge("buf_write_outcome, appending past the size limit", s1, WantPartial(65536))
            val written = size_of(be) - 100
            val pending = k - written
            val r2 = (case+ open_path(be, $F.WriteOnly(), $F.TruncateExisting()) of
              | ~$R.ok(emptying) => (close_fd(emptying); size_of(be) = 0)
              | ~$R.err(_) => false): bool
            val s3 = seen_of($F.buf_flush_outcome(w))
            val r3 = check("buf_flush_outcome, the pending bytes after the file was emptied", s3, WantFull(pending))
            val c = closed_text($F.buf_writer_close_checked(w))
            val total = size_of(be)
            val content = (if total <= 0 then false else if total > 65536 then false
              else holds_pattern(be, total, 0, written)): bool
            val r4 = pending > 0 && total = pending && content && c = "closed"
            val () = (if r4 then () else println! ("FAIL pending bytes: ", pending, " pending, file ", total, ", ", c))
          in r0 && r1 && r2 && r3 && r4 end
        | ~$R.err(_) => false
      end
    | ~$R.err(_) => false): bool
  val () = $A.drop<byte>(fe, be)
  val () = $A.free<byte>($A.thaw<byte>(fe))
in ok && ok2 && ok3 && ok4 end

implement main0 () = let
  val u = unbuffered()
  val b = buffered()
in
  if u && b then println! ("writeoutcome: all cases pass")
  else exit_void(1)
end
