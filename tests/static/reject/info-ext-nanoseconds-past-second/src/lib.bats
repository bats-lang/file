#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R

(* Nanoseconds are under a second: 10^9 is not. *)
#pub fn long_second (): $F.file_birth

implement long_second () = $F.BirthTime($F.FileU64(0, 0, 0, 0), 1000000000)
