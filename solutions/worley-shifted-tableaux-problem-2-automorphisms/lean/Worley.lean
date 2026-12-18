import Std

/-! Rigidity of the unlabelled containment tree of shifted standard Young tableaux.
Worley, Problem 2 (first assertion). Shapes are strict partitions. Individual
tableaux are growth histories, with the box added at step i carrying label i.
No rank-census hypothesis is used. -/
namespace Worley
abbrev Shape := List Nat
def width : Shape → Nat
  | [] => 0
  | x :: _ => x

def Good : Shape → Prop
  | [] => True
  | w :: a => width a < w ∧ Good a

/-- One addable box. The third rule enforces strictness lower the first row. -/
inductive Grow : Shape → Shape → Prop where
  | start : Grow [] [1]
  | top {w a} : Grow (w :: a) ((w+1) :: a)
  | lower {w a b} : Grow a b → width b < w → Grow (w :: a) (w :: b)

variable {a b x y : Shape} {d k w : Nat}

theorem Grow.size (g : Grow a b) : b.sum = a.sum + 1 := by
  induction g with
  | start => simp
  | top => simp only [List.sum_cons]; omega
  | lower _ _ ih => simp only [List.sum_cons]; omega

theorem Grow.good (g : Grow a b) (h : Good a) : Good b := by
  induction g with
  | start => simp [Good, width]
  | top => exact ⟨Nat.lt_succ_of_lt h.1,h.2⟩
  | lower _ hw ih => exact ⟨hw,ih h.2⟩

theorem Grow.bound (g : Grow a b) : width b ≤ width a + 1 := by
  cases g <;> simp [width]

def tri : Nat → Nat
  | 0 => 0
  | n+1 => n+1 + tri n

theorem monoTri {i j : Nat} (h : i ≤ j) : tri i ≤ tri j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri]; omega

theorem strictTri {i j : Nat} (h : i < j) : tri i < tri j := by
  have hh := monoTri h
  rw [tri] at hh
  omega

theorem capacity (ha : Good a) : a.sum ≤ tri (width a) := by
  induction a with
  | nil => simp
  | cons w a ih =>
    have h := Nat.le_trans (ih ha.2) (monoTri (Nat.le_sub_one_of_lt ha.1))
    have hw := ha.1
    cases w with
    | zero => omega
    | succ w => simpa [width,tri] using Nat.add_le_add_left h (w+1)

/-- A diagram strictly below the capacity of a staircase can grow inside it. -/
theorem fill (ha : Good a) (hw : width a ≤ w) (hs : a.sum < tri w) :
    ∃ b, Grow a b ∧ width b ≤ w := by
  induction a generalizing w with
  | nil =>
    cases w with
    | zero => simp [tri] at hs
    | succ w => exact ⟨_, .start, Nat.succ_le_succ (Nat.zero_le _)⟩
  | cons v a ih =>
    change v ≤ w at hw
    by_cases h : v < w
    · exact ⟨_, .top, h⟩
    have e : w = v := by omega
    subst w
    have hv := ha.1
    cases v with
    | zero => omega
    | succ v =>
      rw [List.sum_cons,tri] at hs
      obtain ⟨b,g,hb⟩ := ih ha.2 (Nat.le_of_lt_succ hv) (by omega)
      exact ⟨_, .lower g (Nat.lt_succ_of_le hb), Nat.le_refl _⟩

theorem fork (ha : Good a) (h : a.sum < tri (width a)) :
    ∃ x y, Grow a x ∧ Grow a y ∧ x ≠ y := by
  obtain ⟨x,g,hx⟩ := fill ha (Nat.le_refl _) h
  cases a with
  | nil => simp [width,tri] at h
  | cons v a =>
    refine ⟨x, _, g, .top, ?_⟩
    intro e
    subst x
    simp [width] at hx; omega

theorem unary (ha : Good a) (h : a.sum = tri (width a))
    (gx : Grow a x) (gy : Grow a y) : x = y := by
  have aux : ∀ z, Grow a z → width a < width z := by
    intro z gz
    have hz := capacity (gz.good ha)
    have sz := gz.size
    apply Classical.byContradiction
    intro h'
    have := monoTri (Nat.le_of_not_gt h')
    omega
  have hx := aux x gx
  have hy := aux y gy
  cases gx <;> cases gy <;> first | rfl | (simp [width] at hx hy <;> omega)

/- A finite observation. Matching pairs (including equal pairs) suffices to
distinguish a single child from two. No consistency between depths is assumed. -/
def Pairs (R : Shape → Shape → Prop) (a b : Shape) : Prop :=
  ∀ ⦃x y⦄, Grow a x → Grow a y →
    ∃ u v, Grow b u ∧ Grow b v ∧ (u = v → x = y) ∧ R x u ∧ R y v

def Match : Nat → Shape → Shape → Prop
  | 0, _, _ => True
  | d+1, a, b => Pairs (Match d) a b ∧ Pairs (Match d) b a

theorem Match.rev (h : Match d a b) : Match d b a := by
  cases d with
  | zero => trivial
  | succ => exact ⟨h.2,h.1⟩

theorem Match.step (h : Match (d+1) a b) (g : Grow a x) :
    ∃ y, Grow b y ∧ Match d x y := by
  obtain ⟨u,_,gu,_,_,hu,_⟩ := h.1 g g
  exact ⟨u,gu,hu⟩

/-- Follow a shortest completion to a staircase. A larger width on the
other side would still allow branching when the first side is unary. -/
theorem widthBound (ha : Good a) (hb : Good b) (eq : a.sum = b.sum)
    (m : Match d a b) (fuel : tri (width a) < a.sum + d) :
    width b ≤ width a := by
  induction d generalizing a b with
  | zero => have := capacity ha; omega
  | succ d ih =>
    apply Nat.le_of_not_gt
    intro lt
    have big := strictTri lt
    have cap := capacity ha
    by_cases h : a.sum = tri (width a)
    · obtain ⟨u,v,gu,gv,ne⟩ := fork hb (by omega)
      obtain ⟨x,y,gx,gy,inj,_⟩ := m.2 gu gv
      exact ne (inj (unary ha h gx gy))
    obtain ⟨x,gx,hx⟩ := fill ha (Nat.le_refl _) (by omega)
    obtain ⟨y,gy,hxy⟩ := m.step gx
    have sy := gy.size
    have sx := gx.size
    have bound := monoTri hx
    have r := ih (gx.good ha) (gy.good hb) (by omega) hxy (by omega)
    have : width b ≤ width y := by cases gy <;> simp [width]
    omega

theorem widths (ha : Good a) (hb : Good b) (eq : a.sum = b.sum)
    (m : Match d a b) (fuel : tri a.sum < d) : width a = width b := by
  have l : width a ≤ a.sum := by cases a <;> simp [width]
  have r : width b ≤ b.sum := by cases b <;> simp [width]
  have ll := monoTri l
  have rr := monoTri r
  rw [← eq] at rr
  exact Nat.le_antisymm (widthBound hb ha eq.symm m.rev (by omega))
    (widthBound ha hb eq m (by omega))

theorem advance (ha : Good (w::a)) (hb : Good (w::b)) (eq : a.sum = b.sum)
    (m : Match (d+k) (w::a) (w::b))
    (fuel : tri (w+a.sum+k) < d) :
    Match d ((w+k)::a) ((w+k)::b) := by
  induction k generalizing w with
  | zero => exact m
  | succ k ih =>
    obtain ⟨z,g,hz⟩ := m.step Grow.top
    have ga : Good ((w+1)::a) := Grow.top.good ha
    have gb := g.good hb
    have sz := g.size
    simp only [List.sum_cons] at sz
    change Match (d+k) _ _ at hz
    have e := widths ga gb (by rw [List.sum_cons]; omega) hz (by
      rw [List.sum_cons, show w+1+a.sum = w+a.sum+1 by omega]
      have := monoTri (show w+a.sum+1 ≤ w+a.sum+(k+1) by omega)
      omega)
    have ez : z = (w+1)::b := by
      cases g with
      | top => rfl
      | lower => simp [width] at e
    subst z
    rw [show w+(k+1) = w+1+k by omega]
    exact ih ga gb hz (by rwa [show w+1+a.sum+k = w+a.sum+(k+1) by omega])

theorem strip {z : Shape} (g : Grow (w::b) z) (e : width z = w) :
    ∃ u, z = w::u ∧ Grow b u := by
  cases g with
  | top => simp [width] at e
  | lower h _ => exact ⟨_,rfl,h⟩

/-- Restriction to paths that avoid increasing the frozen first row. -/
theorem restrictRows (ha : Good (w::a)) (hb : Good (w::b)) (eq : a.sum = b.sum)
    (space : width a + k < w) (space' : width b + k < w)
    (m : Match d (w::a) (w::b)) (fuel : tri (w+a.sum+k) + k < d) :
    Match k a b := by
  induction k generalizing a b d with
  | zero => trivial
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      have one : ∀ {p q : Shape}, Good (w::p) → Good (w::q) →
          p.sum = a.sum → q.sum = a.sum →
          width p + (k+1) < w → width q + (k+1) < w →
          Match (d+1) (w::p) (w::q) → Pairs (Match k) p q := by
        intro p q hp hq ep eq' sp sq mp x y gx gy
        have lift : ∀ {z}, Grow p z → Grow (w::p) (w::z) := by
          intro z gz
          exact .lower gz (by have := gz.bound; omega)
        obtain ⟨u,v,gu,gv,inj,mu,mv⟩ := mp.1 (lift gx) (lift gy)
        have drop : ∀ {z t}, Grow p z → Grow (w::q) t → Match d (w::z) t →
            ∃ r, t = w::r ∧ Grow q r ∧ Match k z r := by
          intro z t gz gt mt
          have hz := (lift gz).good hp
          have ht := gt.good hq
          have sz := gz.size
          have st := gt.size
          simp only [List.sum_cons] at st
          have f := monoTri (show w+z.sum ≤ w+a.sum+(k+1) by omega)
          have e := widths hz ht (by rw [List.sum_cons]; omega) mt (by
            rw [List.sum_cons]; omega)
          obtain ⟨r,rfl,gr⟩ := strip gt e.symm
          have sr := gr.size
          have bz := gz.bound
          have br := gr.bound
          exact ⟨r,rfl,gr,ih hz ht (by omega) (by omega) (by omega) mt
            (by rw [show w+z.sum+k = w+a.sum+(k+1) by omega]; omega)⟩
        obtain ⟨r,rfl,gr,mr⟩ := drop gx gu mu
        obtain ⟨s,rfl,gs,ms⟩ := drop gy gv mv
        exact ⟨r,s,gr,gs,fun h => (List.cons.inj (inj (congrArg (List.cons w) h))).2,mr,ms⟩
      exact ⟨one ha hb rfl eq.symm space space' m, one hb ha eq.symm rfl space' space m.rev⟩

/-- Arbitrarily deep finite observations suffice. This replaces the
compactness step of the original proof by induction directly on tails. -/
theorem recover (ha : Good a) (hb : Good b) (eq : a.sum = b.sum)
    (obs : ∀ d, Match d a b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons w b =>
      have := hb.1
      simp only [List.sum_nil,List.sum_cons] at eq
      omega
  | cons w a ih =>
    have hw := ha.1
    have e := widths ha hb eq (obs (tri (w::a).sum + 1)) (by omega)
    cases b with
    | nil => simp only [width] at e; omega
    | cons v b =>
      change w = v at e
      subst v
      have hv := hb.1
      simp only [List.sum_cons] at eq
      have t : a.sum = b.sum := by omega
      suffices a = b by rw [this]
      apply ih ha.2 hb.2 t
      intro k
      let d := tri (w+k+a.sum+k) + k + 1
      have m := advance (k:=k) ha hb t (obs (d+k)) (by
        have := monoTri (show w+a.sum+k ≤ w+k+a.sum+k by omega)
        unfold d; omega)
      exact restrictRows (w:=w+k) ⟨by omega,ha.2⟩ ⟨by omega,hb.2⟩ t
        (by omega) (by omega) m (by unfold d; omega)

/- Histories list the successive nonempty shapes in reverse order.
The empty list represents the empty tableau. -/
abbrev History := List Shape
def lastShape : History → Shape
  | [] => []
  | s :: _ => s

inductive Valid : History → Prop where
  | empty : Valid []
  | add {p s} : Valid p → Grow (lastShape p) s → Valid (s :: p)

def Tableau := {p : History // Valid p}
def root : Tableau := ⟨[],.empty⟩
def shape (p : Tableau) := lastShape p.val
def child (p : Tableau) {s : Shape} (g : Grow (shape p) s) : Tableau :=
  ⟨s :: p.val, .add p.property g⟩

def Edge (p q : Tableau) : Prop := q.val = shape q :: p.val
def Adj (p q : Tableau) : Prop := Edge p q ∨ Edge q p

variable {p q r : Tableau}

theorem inductionTab {P : Tableau → Prop} (base : P root)
    (step : ∀ p, P p → ∀ {s} (g : Grow (shape p) s), P (child p g))
    (p : Tableau) : P p := by
  obtain ⟨l,h⟩ := p
  induction h with
  | empty => exact base
  | @add p s hp g ih => exact step ⟨p,hp⟩ ih g

theorem shapeGood (p : Tableau) : Good (shape p) := by
  induction p using inductionTab with
  | base => exact True.intro
  | @step p ih s g => exact g.good ih

theorem Edge.grow (e : Edge p q) : Grow (shape p) (shape q) := by
  have h := q.property
  rw [e] at h
  cases h with
  | add _ g => exact g

theorem Edge.unique (e : Edge p q) (f : Edge r q) : p = r :=
  Subtype.ext (List.cons.inj (e.symm.trans f)).2

theorem Edge.same (e : Edge p q) (f : Edge p r) (h : shape q = shape r) : q = r :=
  Subtype.ext (e.trans ((congrArg (fun s => s :: p.val) h).trans f.symm))

theorem Edge.asym (e : Edge p q) (f : Edge q p) : False := by
  have := e.grow.size
  have := f.grow.size
  omega

theorem childEdge (p : Tableau) {s} (g : Grow (shape p) s) : Edge p (child p g) := rfl

theorem noParent (p : Tableau) : ¬ Edge p root := by
  intro e
  cases e

theorem rootUnique (e : Adj root p) (f : Adj root q) : p = q := by
  have ep := e.resolve_right (noParent p)
  have eq := f.resolve_right (noParent q)
  exact ep.same eq (unary (shapeGood root) rfl ep.grow eq.grow)

theorem onlyRoot (p : Tableau) (h : ∀ q r, Adj p q → Adj p r → q = r) : p = root := by
  induction p using inductionTab with
  | base => rfl
  | @step p _ s g =>
    have ex : ∃ t, Grow s t := by
      cases s with
      | nil => exact ⟨_,.start⟩
      | cons => exact ⟨_,.top⟩
    obtain ⟨t,gt⟩ := ex
    have e := childEdge p g
    have f := childEdge (child p g) gt
    have same := h _ _ (.inr e) (.inl f)
    exact False.elim (e.asym (Eq.mp (congrArg (Edge (child p g)) same.symm) f))

/-- Only undirected adjacency is given to the permutation. -/
structure Auto (f : Tableau → Tableau) : Prop where
  inj : Function.Injective f
  surj : Function.Surjective f
  adj : ∀ p q, Adj (f p) (f q) ↔ Adj p q

variable {f : Tableau → Tableau}

theorem Auto.fixesRoot (A : Auto f) : f root = root := by
  apply onlyRoot
  intro q r
  obtain ⟨x,rfl⟩ := A.surj q
  obtain ⟨y,rfl⟩ := A.surj r
  intro hx hy
  exact congrArg f (rootUnique ((A.adj _ _).mp hx) ((A.adj _ _).mp hy))

theorem Auto.forward (A : Auto f) (p : Tableau) : ∀ q, Edge p q → Edge (f p) (f q) := by
  induction p using inductionTab with
  | base =>
    intro q e
    apply ((A.adj _ _).mpr (.inl e)).resolve_right
    rw [A.fixesRoot]
    exact noParent _
  | step p ih g =>
    intro q e
    apply ((A.adj _ _).mpr (.inl e)).resolve_right
    intro back
    have prev := childEdge p g
    have eq := A.inj (back.unique (ih _ prev))
    subst q
    exact e.asym prev

theorem Auto.inverse (A : Auto f) : ∃ g, Auto g ∧ ∀ p, g (f p) = p := by
  let g := fun q => Classical.choose (A.surj q)
  have right : ∀ q, f (g q) = q := fun q => Classical.choose_spec (A.surj q)
  have left : ∀ p, g (f p) = p := fun p => A.inj (right (f p))
  refine ⟨g, ⟨?_,fun p => ⟨f p,left p⟩,?_⟩,left⟩
  · intro p q h
    exact (right p).symm.trans ((congrArg f h).trans (right q))
  · intro p q
    rw [← A.adj (g p) (g q),right,right]

theorem observations (d : Nat) : ∀ {f}, Auto f → ∀ p, Match d (shape p) (shape (f p)) := by
  induction d with
  | zero => intros; trivial
  | succ d ih =>
    have one : ∀ {f}, Auto f → ∀ p, Pairs (Match d) (shape p) (shape (f p)) := by
      intro f A p x y gx gy
      have u := A.forward _ _ (childEdge p gx)
      have v := A.forward _ _ (childEdge p gy)
      refine ⟨_,_,u.grow,v.grow,?_,ih A (child p gx),ih A (child p gy)⟩
      intro e
      exact congrArg shape (A.inj (u.same v e))
    intro f A p
    obtain ⟨g,B,left⟩ := A.inverse
    have rev := one B (f p)
    rw [left] at rev
    exact ⟨one A p,rev⟩

theorem Auto.fixes (A : Auto f) (p : Tableau) : f p = p := by
  induction p using inductionTab with
  | base => exact A.fixesRoot
  | step p ih g =>
    have e := childEdge p g
    have h := A.forward _ _ e
    rw [ih] at h
    have eq := e.grow.size.trans h.grow.size.symm
    exact (e.same h (recover (shapeGood _) (shapeGood _) eq
      (fun d => observations d A _))).symm

/-- Worley's Problem 2, first assertion. The tree is not assumed rooted,
labelled, ordered or equipped with a shape-preserving action. -/
theorem rigidity (f : Tableau → Tableau) (inj : Function.Injective f)
    (surj : Function.Surjective f)
    (adj : ∀ p q, Adj (f p) (f q) ↔ Adj p q) : f = id :=
  funext (Auto.fixes ⟨inj,surj,adj⟩)

end Worley
#print axioms Worley.rigidity
