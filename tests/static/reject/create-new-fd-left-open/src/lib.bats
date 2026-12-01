#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* CreatedNew carries the open descriptor, which is linear: a match that
   drops it without closing leaks it, so it is a type error. *)
#pub fn create_and_leak {lb:agz}{n:pos | n < 1048576}
  (path: !$A.borrow(byte, lb, n), path_len: int n): int

implement create_and_leak (path, path_len) =
  case+ $F.file_create_new(path, path_len, $F.WriteOnly(), 384) of
  | ~$F.CreatedNew(f) => 0
  | ~$F.CreateNewExists() => 2
  | ~$F.CreateNewFailed(_) => 3
