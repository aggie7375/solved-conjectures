import Cells
open Worley

/- Two histories reaching the same strict shape. The respective fillings are
   1 2 4       1 2 3
     3           4
Labels are read at absolute coordinates, including the shifted second row. -/
def two : Tableau := child (child root Grow.start) Grow.top
def first : Tableau := child (child two (Grow.lower Grow.start (by decide))) Grow.top
def second : Tableau := child (child two Grow.top) (Grow.lower Grow.start (by decide))
def viewGrid (t : Tableau) :=
  let f := (toFilling t).label
  [[f 0 0, f 0 1, f 0 2], [f 1 0, f 1 1, f 1 2]]

#guard viewGrid first == [[1,2,4],[0,3,0]]
#guard viewGrid second == [[1,2,3],[0,4,0]]
#guard (toHistory (toFilling first)).val == [[3,1],[2,1],[2],[1]]
#guard (toHistory (toFilling second)).val == [[3,1],[3],[2],[1]]
#guard (toHistory (toFilling root)).val == []
#eval viewGrid first
#eval (toHistory (toFilling first)).val
#eval viewGrid second
#eval (toHistory (toFilling second)).val
