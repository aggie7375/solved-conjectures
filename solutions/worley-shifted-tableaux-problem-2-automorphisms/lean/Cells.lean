import Worley

/-! A second, coordinate-based definition and the equivalence of the two trees.
All coordinates are zero based. Labels begin at one. -/
namespace Worley

def rowLen : Shape → Nat → Nat
  | [], _ => 0
  | w :: _, 0 => w
  | _ :: a, i+1 => rowLen a i

/-- Absolute coordinates. Row i starts on the diagonal at column i. -/
def Cell (a : Shape) (i j : Nat) : Prop := i ≤ j ∧ j < i + rowLen a i

variable {a b : Shape} {i j r c w : Nat}

@[simp] theorem noCell : ¬ Cell [] i j := by simp [Cell,rowLen]
@[simp] theorem cellTop : Cell (w::a) 0 j ↔ j < w := by simp [Cell,rowLen]
@[simp] theorem cellTail : Cell (w::a) (i+1) (j+1) ↔ Cell a i j := by
  simp only [Cell,rowLen]; omega

theorem row0 (a : Shape) : rowLen a 0 = width a := by cases a <;> rfl

theorem up (h : Good a) (e : Cell a (i+1) j) : Cell a i j := by
  induction i generalizing a j with
  | zero =>
    cases a with
    | nil => exact (noCell e).elim
    | cons w a =>
      have := h.1
      simp only [Cell,rowLen,row0] at e
      rw [cellTop]; omega
  | succ i ih =>
    cases a with
    | nil => exact (noCell e).elim
    | cons w a =>
      cases j with
      | zero => have := e.1; omega
      | succ j => exact cellTail.mpr (ih h.2 (cellTail.mp e))

theorem shapeExt (ha : Good a) (hb : Good b)
    (eq : ∀ i j, Cell a i j ↔ Cell b i j) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons v b =>
      have := hb.1
      have h := eq 0 0
      simp at h; omega
  | cons w a ih =>
    cases b with
    | nil =>
      have := ha.1
      have h := eq 0 0
      simp at h; omega
    | cons v b =>
      have e := eq 0 w
      have f := eq 0 v
      simp at e f
      have : v = w := by omega
      subst v
      exact congrArg (List.cons w) (ih ha.2 hb.2 (fun i j => by
        simpa only [cellTail] using eq (i+1) (j+1)))

/-- The new cell is (i,j), with every other position unchanged. -/
structure Added (a b : Shape) (i j : Nat) : Prop where
  here : Cell b i j
  rest : ∀ r c, Cell a r c ↔ Cell b r c ∧ ¬ (r = i ∧ c = j)

theorem Added.lower (d : Added a b i j) (w : Nat) :
    Added (w::a) (w::b) (i+1) (j+1) := by
  refine ⟨cellTail.mpr d.here, ?_⟩
  intro r c
  cases r with
  | zero => simp
  | succ r =>
    cases c with
    | zero => simp [Cell]
    | succ c => simpa using d.rest r c

theorem Added.top (w : Nat) (a : Shape) : Added (w::a) ((w+1)::a) 0 w := by
  refine ⟨cellTop.mpr (by omega), ?_⟩
  intro r c
  cases r with
  | zero => simp; omega
  | succ r => simp [Cell,rowLen]

theorem Added.start : Added [] [1] 0 0 := by
  refine ⟨cellTop.mpr (by omega), ?_⟩
  intro r c
  cases r <;> simp [Cell,rowLen] <;> omega

theorem Grow.cell (g : Grow a b) : ∃ i j, Added a b i j := by
  induction g with
  | start => exact ⟨_,_,.start⟩
  | top => exact ⟨_,_,.top _ _⟩
  | lower _ _ ih =>
    obtain ⟨i,j,d⟩ := ih
    exact ⟨_,_,d.lower _⟩

/-- Any cell with no right or lower neighbor can be deleted. -/
theorem removeCorner (hb : Good b) (e : Cell b i j)
    (right : ¬ Cell b i (j+1)) (down : ¬ Cell b (i+1) j) :
    ∃ a, Good a ∧ Grow a b ∧ Added a b i j := by
  induction b generalizing i j with
  | nil => exact (noCell e).elim
  | cons w b ih =>
    have hw := hb.1
    cases i with
    | zero =>
      rw [cellTop] at e right
      have ew : w = j+1 := by omega
      subst w
      cases j with
      | zero =>
        cases b with
        | nil => exact ⟨[],True.intro,.start,.start⟩
        | cons v b =>
          have hv := hb.2.1
          change v < 1 at hw
          omega
      | succ j =>
        rw [cellTail] at down
        simp only [Cell,row0] at down
        exact ⟨(j+1)::b, ⟨by omega,hb.2⟩,.top,.top _ _⟩
    | succ i =>
      cases j with
      | zero => have := e.1; omega
      | succ j =>
        rw [cellTail] at e right down
        obtain ⟨a,ha,g,d⟩ := ih hb.2 e right down
        have h : width a ≤ width b := by cases g <;> simp [width]
        exact ⟨w::a,⟨by omega,ha⟩,.lower g hw,d.lower w⟩

abbrev Grid := Nat → Nat → Nat

/-- A standard shifted filling in matrix coordinates. Zero means unoccupied.
Every label from 1 to the number of boxes occurs exactly once. -/
structure Standard (a : Shape) (f : Grid) : Prop where
  diagram : Good a
  support : ∀ i j, 0 < f i j ↔ Cell a i j
  bound : ∀ i j, f i j ≤ a.sum
  onto : ∀ k, 0 < k → k ≤ a.sum → ∃ i j, f i j = k
  unique : ∀ i j r c, 0 < f i j → f i j = f r c → i = r ∧ j = c
  row : ∀ i j, i ≤ j → Cell a i (j+1) → f i j < f i (j+1)
  col : ∀ i j, Cell a (i+1) j → f i j < f (i+1) j

structure Filling where
  diagram : Shape
  label : Grid
  ok : Standard diagram label

/-- Containment by one box, stated solely using size and agreement on labels. -/
def Cover (F G : Filling) : Prop :=
  G.diagram.sum = F.diagram.sum + 1 ∧
    ∀ i j, 0 < F.label i j → G.label i j = F.label i j

def Neighbors (F G : Filling) : Prop := Cover F G ∨ Cover G F

variable {f g : Grid} {F G H : Filling}

theorem Filling.ext (e : ∀ i j, F.label i j = G.label i j) : F = G := by
  have hs := shapeExt F.ok.diagram G.ok.diagram (fun i j => by
    rw [← F.ok.support, ← G.ok.support, e])
  have ef : F.label = G.label := funext fun i => funext (e i)
  cases F; cases G
  congr

theorem Cover.low (h : Cover F G) (i j : Nat) (lo : G.label i j ≤ F.diagram.sum) :
    F.label i j = G.label i j := by
  by_cases pos : 0 < F.label i j
  · exact (h.2 _ _ pos).symm
  by_cases pg : 0 < G.label i j
  · obtain ⟨r,c,er⟩ := F.ok.onto _ pg lo
    have ep : 0 < F.label r c := by omega
    obtain ⟨rfl,rfl⟩ := G.ok.unique i j r c pg (by rw [h.2 _ _ ep,er])
    exact er
  omega

theorem Cover.parent (h : Cover F G) (k : Cover H G) : F = H := by
  apply Filling.ext
  intro i j
  have e := h.1
  have d := k.1
  by_cases l : G.label i j ≤ F.diagram.sum
  · exact (h.low i j l).trans (k.low i j (by omega)).symm
  have u := h.2 i j
  have v := k.2 i j
  have := F.ok.bound i j
  have := H.ok.bound i j
  omega

theorem Cover.same (h : Cover F G) (k : Cover F H) (e : G.diagram = H.diagram) :
    G = H := by
  apply Filling.ext
  intro i j
  by_cases p : 0 < F.label i j
  · rw [h.2 _ _ p,k.2 _ _ p]
  have eq : 0 < G.label i j ↔ 0 < H.label i j := by
    rw [G.ok.support,H.ok.support,e]
  have := G.ok.bound i j
  have := H.ok.bound i j
  have := h.1
  have := k.1
  have := h.low i j
  have := k.low i j
  omega

theorem blank : Standard [] (fun _ _ => 0) := by
  constructor
  · trivial
  · simp
  · simp
  · simp; omega
  · simp
  · simp
  · simp

/-- Paint any newly occupied cell with the size of the new diagram. -/
def ink (b : Shape) (f : Grid) : Grid := fun i j =>
  if f i j > 0 then f i j else if i ≤ j ∧ j < i + rowLen b i then b.sum else 0

theorem ink.old (b : Shape) (p : 0 < f i j) : ink b f i j = f i j := ite_eq_left p

theorem ink.fresh (p : ¬ 0 < f i j) (e : Cell b i j) : ink b f i j = b.sum := by
  unfold Cell at e
  unfold ink
  rw [ite_eq_right p, ite_eq_left e]

theorem ink.step (h : Standard a f) (gb : Grow a b)
    (ne : ¬ (i = r ∧ j = c)) (prev : Cell a r c → Cell a i j)
    (e : Cell b r c) (lt : Cell a r c → f i j < f r c) :
    ink b f i j < ink b f r c := by
  obtain ⟨u,v,d⟩ := gb.cell
  by_cases hr : Cell a r c
  · rw [ink.old _ ((h.support _ _).mpr hr), ink.old _ ((h.support _ _).mpr (prev hr))]
    exact lt hr
  rw [ink.fresh (fun p => hr ((h.support _ _).mp p)) e]
  have := h.bound i j
  have := gb.size
  by_cases p : 0 < f i j
  · rw [ink.old _ p]; omega
  have : ¬ Cell b i j := by
    intro z
    have same : i = r ∧ j = c := by
      have aa := d.rest i j
      have bb := d.rest r c
      have := h.support i j
      grind
    grind
  unfold Cell at this
  rw [ink, ite_eq_right p, ite_eq_right this]
  omega

theorem ink.valid (h : Standard a f) (gb : Grow a b) : Standard b (ink b f) := by
  obtain ⟨u,v,d⟩ := gb.cell
  have sz := gb.size
  have supp : ∀ i j, 0 < ink b f i j ↔ Cell b i j := by
    intro i j
    have eq := h.support i j
    have := d.rest i j
    by_cases p : 0 < f i j
    · rw [ink.old _ p]
      exact iff_of_true p ((d.rest _ _).mp (eq.mp p)).1
    unfold ink Cell
    rw [ite_eq_right p]
    split <;> omega
  have newPos : ∀ i j, 0 < ink b f i j → ¬ 0 < f i j →
      (i = u ∧ j = v) ∧ ink b f i j = b.sum := by
    intro i j pos neg
    have e := (supp i j).mp pos
    have := d.rest i j
    have := h.support i j
    exact ⟨by grind,ink.fresh neg e⟩
  refine ⟨gb.good h.diagram,supp,?_,?_,?_,?_,?_⟩
  · intro i j
    have := h.bound i j
    unfold ink
    split <;> try split
    all_goals omega
  · intro k pos le
    by_cases l : k ≤ a.sum
    · obtain ⟨i,j,eq⟩ := h.onto k pos l
      exact ⟨i,j,(ink.old b (show 0 < f i j by omega)).trans eq⟩
    have neg : ¬ 0 < f u v := fun p =>
      ((d.rest u v).mp ((h.support _ _).mp p)).2 ⟨rfl,rfl⟩
    exact ⟨u,v,(ink.fresh neg d.here).trans (by omega)⟩
  · intro i j r c pos eq
    have pos' : 0 < ink b f r c := eq ▸ pos
    have := h.bound i j
    have := h.bound r c
    by_cases p : 0 < f i j <;> by_cases q : 0 < f r c
    · rw [ink.old _ p,ink.old _ q] at eq
      exact h.unique _ _ _ _ p eq
    · have := newPos r c pos' q
      rw [ink.old _ p] at eq; omega
    · have := newPos i j pos p
      rw [ink.old _ q] at eq; omega
    · have := newPos i j pos p
      have := newPos r c pos' q
      omega
  · intro i j le e
    exact ink.step h gb (by omega) (fun z => ⟨le,by have := z.2; omega⟩)
      e (h.row i j le)
  · intro i j e
    exact ink.step h gb (by omega) (up h.diagram) e (h.col i j)

def paint : History → Grid
  | [] => fun _ _ => 0
  | s :: p => ink s (paint p)

theorem paint_valid {p : History} (h : Valid p) : Standard (lastShape p) (paint p) := by
  induction h with
  | empty => exact blank
  | add _ g ih => exact ink.valid ih g

def toFilling (p : Tableau) : Filling := ⟨shape p,paint p.val,paint_valid p.property⟩

variable {p q : Tableau}

theorem paintCover (e : Edge p q) : Cover (toFilling p) (toFilling q) := by
  refine ⟨e.grow.size,?_⟩
  intro i j pos
  change paint q.val i j = paint p.val i j
  rw [e]
  exact ink.old _ pos

/-- Restrict the grid to labels at most n. -/
def cut (n : Nat) (g : Grid) : Grid := fun i j =>
  if g i j ≤ n then g i j else 0

theorem cut.keep (le : g i j ≤ a.sum) : cut a.sum g i j = g i j := ite_eq_left le

theorem cut.valid (h : Standard b g) (ha : Good a) (gb : Grow a b)
    (D : Added a b i j) (last : g i j = b.sum) : Standard a (cut a.sum g) := by
  have sz := gb.size
  have keep : ∀ r c, Cell a r c → g r c ≤ a.sum := by
    intro r c z
    obtain ⟨p,ne⟩ := (D.rest _ _).mp z
    have := h.bound r c
    have neq : g r c ≠ g i j :=
      fun e => ne (h.unique _ _ _ _ ((h.support _ _).mpr p) e)
    omega
  refine ⟨ha,?_,?_,?_,?_,?_,?_⟩
  · intro r c
    rw [D.rest, ← h.support]
    unfold cut
    split
    · rename_i le
      refine ⟨fun p => ⟨p,?_⟩,And.left⟩
      rintro ⟨rfl,rfl⟩
      omega
    · rename_i gt
      have := h.bound r c
      have := h.unique r c i j (by omega) (by omega)
      simp [this]
  · intro r c
    unfold cut; split <;> omega
  · intro k pos le
    obtain ⟨r,c,e⟩ := h.onto k pos (by omega)
    exact ⟨r,c,(cut.keep (a:=a) (g:=g) (i:=r) (j:=c) (by omega)).trans e⟩
  · intro u v r c p e
    unfold cut at p e
    by_cases l : g u v ≤ a.sum
    · rw [ite_eq_left l] at p e
      split at e
      · exact h.unique _ _ _ _ p e
      · omega
    · rw [ite_eq_right l] at p; omega
  · intro r c le z
    have prev : Cell a r c := ⟨le,by have := z.2; omega⟩
    rw [cut.keep (keep _ _ prev),cut.keep (keep _ _ z)]
    exact h.row _ _ le ((D.rest _ _).mp z).1
  · intro r c z
    rw [cut.keep (keep _ _ (up ha z)),cut.keep (keep _ _ z)]
    exact h.col _ _ ((D.rest _ _).mp z).1

theorem predecessor (G : Filling) (pos : 0 < G.diagram.sum) :
    ∃ F, Cover F G ∧ Grow F.diagram G.diagram := by
  obtain ⟨i,j,last⟩ := G.ok.onto _ pos (Nat.le_refl _)
  have e := (G.ok.support i j).mp (show 0 < G.label i j by omega)
  have right : ¬ Cell G.diagram i (j+1) := by
    intro z
    have := G.ok.row _ _ e.1 z
    have := G.ok.bound i (j+1)
    omega
  have down : ¬ Cell G.diagram (i+1) j := by
    intro z
    have := G.ok.col _ _ z
    have := G.ok.bound (i+1) j
    omega
  obtain ⟨a,ha,gb,D⟩ := removeCorner G.ok.diagram e right down
  refine ⟨⟨a,_,cut.valid G.ok ha gb D last⟩,⟨gb.size,?_⟩,gb⟩
  intro r c p
  change 0 < cut a.sum G.label r c at p
  change G.label r c = cut a.sum G.label r c
  unfold cut at *
  split at p
  · rename_i le
    exact (ite_eq_left le).symm
  · omega

theorem ontoFilling : Function.Surjective toFilling := by
  intro G
  generalize e : G.diagram.sum = n
  induction n generalizing G with
  | zero =>
    refine ⟨root,Filling.ext ?_⟩
    intro i j
    change 0 = G.label i j
    have := G.ok.bound i j
    omega
  | succ n ih =>
    obtain ⟨F,h,g⟩ := predecessor G (by omega)
    obtain ⟨p,rfl⟩ := ih F (by have := h.1; omega)
    exact ⟨child p g,(paintCover (childEdge p g)).same h rfl⟩

theorem paintInj : Function.Injective toFilling := by
  intro p
  induction p using inductionTab with
  | base =>
    intro q
    induction q using inductionTab with
    | base => intro; rfl
    | step q _ g =>
      intro e
      have h := (paintCover (childEdge q g)).1
      rw [← e] at h
      change 0 = _ + 1 at h
      omega
  | step p ih g =>
    intro q
    induction q using inductionTab with
    | base =>
      intro e
      have h := (paintCover (childEdge p g)).1
      rw [e] at h
      change 0 = _ + 1 at h
      omega
    | step q _ k =>
      intro e
      have h := paintCover (childEdge p g)
      rw [e] at h
      have ep := ih (h.parent (paintCover (childEdge q k)))
      subst q
      exact (childEdge p g).same (childEdge p k) (congrArg Filling.diagram e)

/-- Scan row ends, shifting both coordinates when moving down one row.
Only called on valid diagrams with a positive maximum in the inverse. -/
def shrink (n : Nat) (f : Grid) : Shape → Shape
  | [] => []
  | w::a => if f 0 (w-1) = n then
               if w = 1 then a else (w-1)::a
             else w :: shrink n (fun r c => f (r+1) (c+1)) a

theorem shrinkStep (g : Grow a b) (ha : Good a) (n : Nat) (f : Grid)
    (old : ∀ i j, Cell a i j → f i j ≠ n)
    (newBox : ∀ i j, Cell b i j → ¬ Cell a i j → f i j = n) :
    shrink n f b = a := by
  induction g generalizing f with
  | start =>
    have t := newBox 0 0 (by simp) noCell
    simp [shrink,t]
  | @top w a =>
    have := ha.1
    have t := newBox 0 w (by simp) (by simp)
    simp [shrink,t,show w ≠ 0 by omega]
  | @lower w a b g lt ih =>
    have := ha.1
    have t := old 0 (w-1) (by simp; omega)
    rw [shrink,ite_eq_right t]
    refine congrArg (List.cons w) (ih ha.2 _ ?_ ?_)
    · exact fun i j h => old _ _ (cellTail.mpr h)
    · exact fun i j h no => newBox _ _ (cellTail.mpr h) (fun e => no (cellTail.mp e))

/-- Read off successive shapes by deleting labels n, n-1, ..., 1.
The grid can stay unchanged since deleted boxes lie outside the next shape. -/
def readBack (f : Grid) : Nat → Shape → History
  | 0, _ => []
  | n+1, b => b :: readBack f n (shrink (n+1) f b)

theorem readPaint (p : Tableau) (f : Grid)
    (onShape : ∀ i j, Cell (shape p) i j → f i j = (toFilling p).label i j) :
    readBack f (shape p).sum (shape p) = p.val := by
  induction p using inductionTab with
  | base => rfl
  | @step p ih s g =>
    change readBack f s.sum s = s :: p.val
    have h := paintCover (childEdge p g)
    have old : ∀ i j, Cell (shape p) i j → f i j = (toFilling p).label i j := by
      intro i j e
      have pos := ((toFilling p).ok.support i j).mpr e
      have eq := h.2 i j pos
      exact (onShape i j (((toFilling (child p g)).ok.support _ _).mp
        (eq.symm ▸ pos))).trans eq
    have sh : shrink ((shape p).sum + 1) f s = shape p := by
      apply shrinkStep g (shapeGood p)
      · intro i j e
        rw [old i j e]
        exact Nat.ne_of_lt (Nat.lt_succ_of_le ((toFilling p).ok.bound _ _))
      · intro i j e neg
        rw [onShape i j e]
        have no : ¬ 0 < paint p.val i j :=
          fun hp => neg (((toFilling p).ok.support _ _).mp hp)
        exact (ink.fresh no e).trans g.size
    rw [g.size,readBack,sh,ih old]

def decode (F : Filling) : History := readBack F.label F.diagram.sum F.diagram

theorem decodeValid (F : Filling) : Valid (decode F) := by
  obtain ⟨p,rfl⟩ := ontoFilling F
  have e : decode (toFilling p) = p.val := readPaint p _ (fun _ _ _ => rfl)
  rw [e]
  exact p.property

def toHistory (F : Filling) : Tableau := ⟨decode F,decodeValid F⟩

@[simp] theorem read_paint (p : Tableau) : toHistory (toFilling p) = p :=
  Subtype.ext (readPaint p _ (fun _ _ _ => rfl))

@[simp] theorem paint_read (F : Filling) : toFilling (toHistory F) = F := by
  obtain ⟨p,rfl⟩ := ontoFilling F
  rw [read_paint]

theorem cover_iff (p q : Tableau) :
    Cover (toFilling p) (toFilling q) ↔ Edge p q := by
  refine ⟨?_,paintCover⟩
  intro h
  have e := h.1
  obtain ⟨F,u,g⟩ := predecessor (toFilling q) (by omega)
  have he := u.parent h
  subst F
  have eq := (paintCover (childEdge p g)).same h rfl
  exact paintInj eq ▸ childEdge p g

theorem neighbors_iff (p q : Tableau) :
    Neighbors (toFilling p) (toFilling q) ↔ Adj p q :=
  or_congr (cover_iff p q) (cover_iff q p)

theorem read_neighbors (F G : Filling) :
    Adj (toHistory F) (toHistory G) ↔ Neighbors F G := by
  rw [← neighbors_iff,paint_read,paint_read]

/-- Two-sided, directed graph isomorphism. The inverse is executable. -/
theorem history_filling_equivalence :
    (∀ p, toHistory (toFilling p) = p) ∧
    (∀ F, toFilling (toHistory F) = F) ∧
    (∀ p q, Edge p q ↔ Cover (toFilling p) (toFilling q)) ∧
    (∀ F G, Cover F G ↔ Edge (toHistory F) (toHistory G)) := by
  refine ⟨read_paint,paint_read,fun p q => (cover_iff p q).symm,?_⟩
  intro F G
  rw [← cover_iff,paint_read,paint_read]

/-- Rigidity for ordinary unmarked shifted cell fillings, with only
undirected one-cell containment supplied to the permutation. -/
theorem filling_rigidity (f : Filling → Filling) (inj : Function.Injective f)
    (surj : Function.Surjective f)
    (adj : ∀ F G, Neighbors (f F) (f G) ↔ Neighbors F G) : f = id := by
  let t := fun p => toHistory (f (toFilling p))
  have ti : Function.Injective t := by
    intro p q h
    have e := congrArg toFilling h
    simp only [t,paint_read] at e
    exact paintInj (inj e)
  have ts : Function.Surjective t := by
    intro p
    obtain ⟨F,h⟩ := surj (toFilling p)
    exact ⟨toHistory F,by simp only [t,paint_read,h,read_paint]⟩
  have ta : ∀ p q, Adj (t p) (t q) ↔ Adj p q := by
    intro p q
    exact (read_neighbors _ _).trans ((adj _ _).trans (neighbors_iff p q))
  have tr := rigidity t ti ts ta
  funext F
  have e := congrArg toFilling (congrFun tr (toHistory F))
  simpa only [t,paint_read,id_eq] using e

end Worley

#print axioms Worley.history_filling_equivalence
#print axioms Worley.filling_rigidity
