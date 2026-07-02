RAW
import VersoManual
import Mathlib
import FamiliesOfMaps.Statement

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.code.warnLineLength 600
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

#doc (Manual) "7.2. The Regular Triangulation" =>
%%%
tag := "regular"
file := some "regular"
number := false
%%%
END
B
M 552-557
C original/Submission/Regular.lean 27-41
C original/Submission/Regular.lean 42-47
P
P The Lean development takes the five steps (a)–(e) of the informal proof in a
P slightly different order — gluing first, then tilting, genericity, covering,
P and assembly — so we follow the code, keeping the informal lettering.
P
H (7.2.c) Gluing
M 583-599
C original/Submission/Regular.lean 49-107
H (7.2.b) Downward closure (tilting)
M 571-581
P
P The tilting function is built from a linear functional with prescribed values
P on a linearly independent family:
P
C original/Submission/Regular.lean 109-147
C original/Submission/Regular.lean 149-194
C original/Submission/Regular.lean 196-205
H (7.2.a) Genericity
M 559-569
C original/Submission/Regular.lean 207-255
H (7.2.d) Covering
M 601-602
P
P _Optimal implies covering_ (the Lean development proves this direction first).
P Let $`\ell` be feasible and maximize the value at $`x`;
M 652-657
C original/Submission/Regular.lean 257-297
M 604-611
M 613-619
P
P In Lean, closedness of the cone is Weyl's theorem, via conic Carathéodory:
P
C original/Submission/Regular.lean 299-328
C original/Submission/Regular.lean 330-416
C original/Submission/Regular.lean 418-448
M 621-627
M 629-636
M 638-649
C original/Submission/Regular.lean 450-557
C original/Submission/Regular.lean 559-627
C original/Submission/Regular.lean 629-639
H (7.2.e) Assembly
M 659-664
C original/Submission/Regular.lean 641-644
C original/Submission/Regular.lean 646-664
C original/Submission/Regular.lean 666-677
C original/Submission/Regular.lean 679-686
C original/Submission/Regular.lean 688-699
