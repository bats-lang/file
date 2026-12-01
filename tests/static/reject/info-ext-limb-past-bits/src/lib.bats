#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* A limb is 16 bits: 65536 is not one. *)
#pub fn big_limb (): $F.file_u64

implement big_limb () = $F.FileU64(65536, 0, 0, 0)
