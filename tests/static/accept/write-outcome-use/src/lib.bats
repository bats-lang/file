#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* write-outcome (#60): every write that answers a write_outcome, each
   constructor matched; a PartialWrite's count is below what was wanted,
   and FullWrite's is what was wanted, both by type *)
fn below {w,n:int | w < n} (w: int w, n: int n): int = n - w

fn taken {n:nat} (o: $F.write_outcome(n), n: int n): int =
  case+ o of
  | ~$F.FullWrite(k) => k
  | ~$F.PartialWrite(w, m) => m - below(w, m)
  | ~$F.EmptyWrite() => 0
  | ~$F.FailedWrite(e) => let val _ = $F.io_error_text(e) in 0 end

#pub fn write_all_ways {lb:agz}{n:pos}
  (fd: $F.fd, data: !$A.borrow(byte, lb, n), len: int n): int

implement write_all_ways (fd, data, len) = let
  val a = taken($F.file_write_outcome(fd, data, len), len)
  val w = $F.buf_writer_create(fd)
  val b = taken($F.buf_write_outcome(w, data, len), len)
  val c = taken($F.buf_write_byte_outcome(w, 65), 1)
  val d = (case+ $F.buf_flush_outcome(w) of
    | ~$F.FullWrite(k) => k
    | ~$F.PartialWrite(k, _) => k
    | ~$F.EmptyWrite() => 0
    | ~$F.FailedWrite(_) => 0): int
  val () = (case+ $F.buf_writer_close_checked(w) of
    | ~$F.Closed() => () | ~$F.FlushFailed(_) => () | ~$F.CloseFailed(_) => ()
    | ~$F.FlushAndCloseFailed(_, _) => ())
in a + b + c + d end
