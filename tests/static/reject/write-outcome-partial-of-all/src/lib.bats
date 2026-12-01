#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* write-outcome (#60): a PartialWrite's count is below what was wanted
   (some, not all), so a PartialWrite of all four bytes is a type error *)
fn all_four (): $F.write_outcome(4) = $F.PartialWrite(4, 4)
