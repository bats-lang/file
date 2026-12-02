#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* write-outcome (#60): a write's outcome is linear: dropping it unread
   would lose a failed or partial write, so it is a type error. *)
#pub fn write_and_forget {lb:agz}{n:pos}
  (fd: !$F.fd, data: !$A.borrow(byte, lb, n), len: int n): void

implement write_and_forget (fd, data, len) = let
  val outcome = $F.file_write_outcome(fd, data, len)
in () end
