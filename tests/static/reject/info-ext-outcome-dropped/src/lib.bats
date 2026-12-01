#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* The outcome is linear: dropping it unread would lose the inode, the birth
   time and the reason it failed, so it is a type error. *)
#pub fn info_and_forget {lb:agz}{n:pos | n < 1048576}
  (path: !$A.borrow(byte, lb, n), path_len: int n): void

implement info_and_forget (path, path_len) = let
  val outcome = $F.file_info_ext(path, path_len)
in () end
