#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* Every outcome of the exclusive create, each constructor named, and the
   descriptor of CreatedNew closed: the control of the reject fixtures of
   keyword create-new. *)
#pub fn create_lock {lb:agz}{n:pos | n < 1048576}
  (path: !$A.borrow(byte, lb, n), path_len: int n): int

implement create_lock (path, path_len) =
  case+ $F.file_create_new(path, path_len, $F.WriteOnly(), 384) of
  | ~$F.CreatedNew(f) => (case+ $F.file_close(f) of ~$R.ok(_) => 0 | ~$R.err(_) => 1)
  | ~$F.CreateNewExists() => 2
  | ~$F.CreateNewFailed(_) => 3
