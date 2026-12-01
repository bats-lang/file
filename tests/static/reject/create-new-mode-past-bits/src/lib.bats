#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* A mode is the permission bits, 0 to 07777 (4095): 4096 is not one. *)
#pub fn create_with_big_mode {lb:agz}{n:pos | n < 1048576}
  (path: !$A.borrow(byte, lb, n), path_len: int n): int

implement create_with_big_mode (path, path_len) =
  case+ $F.file_create_new(path, path_len, $F.WriteOnly(), 4096) of
  | ~$F.CreatedNew(f) => (case+ $F.file_close(f) of ~$R.ok(_) => 0 | ~$R.err(_) => 1)
  | ~$F.CreateNewExists() => 2
  | ~$F.CreateNewFailed(_) => 3
