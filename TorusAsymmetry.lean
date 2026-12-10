/-!
# Asymmetry of 2-Step Transit Probabilities in the k-Dimensional Discrete Torus

Resolves the open problem of Ron Gray and Robert Johnson (Section 6 of
arXiv:2310.18163, "A collection of open problems in celebration of Imre Leader's
60th birthday", and Question 1 of Gray & Johnson, Discrete Math. 348 (2025)):

1. Universal Upper Bound (all dimensions `k ≥ 1`, all `n ≥ 3`):
   For every balanced red-blue colouring of the `k`-dimensional discrete torus
   `T_n^k`, the 2-step stay probabilities `(p_R, p_B)` satisfy `2 * p_B ≥ p_R`,
   `2 * p_R ≥ p_B`, and all supporting inequalities of the conjectured convex
   hull `C_k`, and hence `(p_R, p_B) ∈ C_k` via an explicit 4-vertex convex
   combination.

2. Exact 1D + 4-Cycle Decomposition Identity (all `k ≥ 1`, all `n ≥ 3`, even
   unbalanced colourings):
     `Δ(col) = ∑_{i} Δ_1D(col, i) + ∑_{i < j} ∑_{v} f_Q(col, v, i, j) ≥ 0`.

3. Complete Resolution for `k = 3`:
   Explicit balanced 2-colourings of `T_n^3` asymptotically achieving every
   extreme point of `C_3` with explicit `O(1/m)` error bounds, proving
   `P(T^3) = C_3`.
-/

namespace TorusAsymmetry

/-! ## Section 1: Discrete Torus `T_n^k` and Vertex Sums -/

/-- A vertex of the `k`-dimensional discrete torus `T_n^k = (Z/nZ)^k`. -/
abbrev Vert (k n : Nat) := Fin k → Fin n

/-- Shift a single coordinate modulo `n` by `+1` (`pos = true`) or `-1` (`pos = false`). -/
def shiftCoord {n : Nat} (a : Fin n) (pos : Bool) : Fin n :=
  match pos with
  | true  => ⟨(a.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩
  | false => ⟨(a.val + (n - 1)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

theorem shiftCoord_true_false {n : Nat} (a : Fin n) :
    shiftCoord (shiftCoord a true) false = a := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  apply Fin.ext
  change ((a.val + 1) % n + (n - 1)) % n = a.val
  rw [Nat.mod_add_mod]
  have h : a.val + 1 + (n - 1) = a.val + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

theorem shiftCoord_false_true {n : Nat} (a : Fin n) :
    shiftCoord (shiftCoord a false) true = a := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  apply Fin.ext
  change ((a.val + (n - 1)) % n + 1) % n = a.val
  rw [Nat.mod_add_mod]
  have h : a.val + (n - 1) + 1 = a.val + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

/-- Move one step from vertex `v` along coordinate `i` in direction `pos` (`+e_i` or `-e_i`). -/
def step {k n : Nat} (v : Vert k n) (i : Fin k) (pos : Bool) : Vert k n :=
  fun j => if j = i then shiftCoord (v j) pos else v j

theorem step_inv {k n : Nat} (v : Vert k n) (i : Fin k) (pos : Bool) :
    step (step v i pos) i (!pos) = v := by
  funext j
  simp only [step]
  by_cases h : j = i
  · subst h
    simp only [ite_true]
    cases pos
    · exact shiftCoord_false_true (v j)
    · exact shiftCoord_true_false (v j)
  · simp [h]

theorem step_true_false {k n : Nat} (v : Vert k n) (i : Fin k) :
    step (step v i true) i false = v := step_inv v i true

theorem step_false_true {k n : Nat} (v : Vert k n) (i : Fin k) :
    step (step v i false) i true = v := step_inv v i false

theorem step_comm {k n : Nat} (v : Vert k n) (i j : Fin k) (hi : i ≠ j) (b1 b2 : Bool) :
    step (step v i b1) j b2 = step (step v j b2) i b1 := by
  funext m
  simp only [step]
  by_cases h1 : m = j
  · subst h1
    have h2 : m ≠ i := Ne.symm hi
    simp [h2]
  · by_cases h2 : m = i
    · subst h2
      simp [h1]
    · simp [h1, h2]

/-- For `n ≥ 3`, the `2k` neighbours `step v i b` of `v` are pairwise distinct. -/
theorem step_injective {k n : Nat} (hn : 3 ≤ n) (v : Vert k n)
    (i1 i2 : Fin k) (b1 b2 : Bool)
    (h : step v i1 b1 = step v i2 b2) : i1 = i2 ∧ b1 = b2 := by
  have hmod_add1 : ∀ x : Nat, x < n → (x + 1) % n = if x + 1 < n then x + 1 else 0 := by
    intro x hx
    by_cases h1 : x + 1 < n
    · simp [h1, Nat.mod_eq_of_lt h1]
    · have heq : x + 1 = n := by omega
      simp [heq, Nat.mod_self]
  have hmod_sub1 : ∀ x : Nat, x < n → (x + (n - 1)) % n = if x = 0 then n - 1 else x - 1 := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0
      simp only [Nat.zero_add, ite_true]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [h0, ite_false]
      have heq : x + (n - 1) = (x - 1) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hne : ∀ (a : Fin n) (b : Bool), shiftCoord a b ≠ a := by
    intro a b heq
    have hv := congrArg Fin.val heq
    have hlt := a.isLt
    cases b
    · change (a.val + (n - 1)) % n = a.val at hv
      rw [hmod_sub1 a.val hlt] at hv
      split at hv <;> omega
    · change (a.val + 1) % n = a.val at hv
      rw [hmod_add1 a.val hlt] at hv
      split at hv <;> omega
  by_cases hi : i1 = i2
  · subst hi
    refine ⟨rfl, ?_⟩
    cases b1 <;> cases b2
    · rfl
    · exfalso
      have hv := congrArg (fun f => (f i1).val) h
      simp only [step, ite_true] at hv
      change ((v i1).val + (n - 1)) % n = ((v i1).val + 1) % n at hv
      have hlt := (v i1).isLt
      rw [hmod_sub1 _ hlt, hmod_add1 _ hlt] at hv
      split at hv <;> split at hv <;> omega
    · exfalso
      have hv := congrArg (fun f => (f i1).val) h
      simp only [step, ite_true] at hv
      change ((v i1).val + 1) % n = ((v i1).val + (n - 1)) % n at hv
      have hlt := (v i1).isLt
      rw [hmod_add1 _ hlt, hmod_sub1 _ hlt] at hv
      split at hv <;> split at hv <;> omega
    · rfl
  · exfalso
    have hv := congrArg (fun f => f i1) h
    simp only [step, ite_true, hi, ite_false] at hv
    exact hne (v i1) b1 hv

/-! ### Lists of all vertices and integer summation -/

/-- Sum of an integer-valued function over a list. -/
def listSum {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

theorem listSum_nil {α : Type} (f : α → Int) : listSum [] f = 0 := rfl

theorem listSum_cons_aux {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem listSum_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    listSum (a :: t) f = f a + listSum t f := by
  unfold listSum
  simp only [List.foldl_cons, Int.zero_add]
  exact listSum_cons_aux t f (f a)

theorem listSum_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f := by
  induction l1 with
  | nil => simp [listSum_nil]
  | cons a t ih =>
    simp only [List.cons_append, listSum_cons, ih]
    omega

theorem listSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    listSum (l.map g) f = listSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, listSum_cons, ih]

theorem listSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    listSum (l.flatMap g) f = listSum l (fun x => listSum (g x) f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, listSum_append, listSum_cons, ih]

theorem listSum_add {α : Type} (l : List α) (f g : α → Int) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a t ih => simp only [listSum_cons, ih]; omega

theorem listSum_sub {α : Type} (l : List α) (f g : α → Int) :
    listSum l (fun x => f x - g x) = listSum l f - listSum l g := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a t ih => simp only [listSum_cons, ih]; omega

theorem listSum_const_mul {α : Type} (l : List α) (c : Int) (f : α → Int) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a t ih => simp only [listSum_cons, ih, Int.mul_add]

theorem listSum_const {α : Type} (l : List α) (c : Int) :
    listSum l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a t ih =>
    simp only [listSum_cons, ih, List.length_cons]
    have : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
    omega

theorem listSum_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [listSum_cons, listSum_cons, h a (List.Mem.head _),
        ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem listSum_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ listSum l f := by
  induction l with
  | nil => simp [listSum_nil]
  | cons a t ih =>
    rw [listSum_cons]
    have h1 := h a (List.Mem.head _)
    have h2 := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem listSum_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    listSum l1 (fun x => listSum l2 (fun y => f x y)) =
    listSum l2 (fun y => listSum l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
    simp only [listSum_nil]
    have h0 : listSum l2 (fun _ => (0 : Int)) = 0 := by rw [listSum_const]; simp
    exact h0.symm
  | cons a t ih =>
    simp only [listSum_cons, listSum_add, ih]

/-- Cons an element onto a vector `Fin k → Fin n`. -/
def vcons {k n : Nat} (a : Fin n) (v : Vert k n) : Vert (k + 1) n :=
  fun i => if h : i.val = 0 then a else v ⟨i.val - 1, by omega⟩

/-- Exhaustive list of all vertices of `T_n^k`. -/
def allVerts : (k n : Nat) → List (Vert k n)
  | 0, _ => [fun i => Fin.elim0 i]
  | k + 1, n => (List.finRange n).flatMap fun a => (allVerts k n).map (vcons a)

theorem list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem allVerts_length (k n : Nat) : (allVerts k n).length = n ^ k := by
  induction k with
  | zero => simp [allVerts]
  | succ k ih =>
    simp only [allVerts, List.length_flatMap, List.length_map, ih]
    rw [list_sum_map_const, List.length_finRange, Nat.pow_succ, Nat.mul_comm]

/-- Sum over all vertices of `T_n^k`. -/
def sumVerts {k n : Nat} (f : Vert k n → Int) : Int :=
  listSum (allVerts k n) f

/-! ### Cyclic shift invariance on `List.finRange n` and `sumVerts` -/

theorem listSum_finRange_shift_true {n : Nat} (f : Fin n → Int) :
    listSum (List.finRange n) (fun a => f (shiftCoord a true)) =
    listSum (List.finRange n) f := by
  cases n with
  | zero => simp [List.finRange, listSum_nil]
  | succ m =>
    have haux : ∀ (t : Nat) (ht : t ≤ m),
        listSum ((List.finRange (m + 1)).take t) (fun a => f (shiftCoord a true)) =
        listSum ((List.finRange (m + 1)).take (t + 1)) f - f ⟨0, Nat.zero_lt_succ m⟩ := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [List.take_zero, listSum_nil]
        have h1 : (List.finRange (m + 1)).take 1 = [⟨0, Nat.zero_lt_succ m⟩] := by
          rw [List.finRange_succ]
          simp
        rw [h1, listSum_cons, listSum_nil]
        omega
      | succ t ih =>
        intro ht
        have htake1 : (List.finRange (m + 1)).take (t + 1) =
            (List.finRange (m + 1)).take t ++ [⟨t, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        have htake2 : (List.finRange (m + 1)).take (t + 2) =
            (List.finRange (m + 1)).take (t + 1) ++ [⟨t + 1, by omega⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        rw [htake1, listSum_append, listSum_cons, listSum_nil,
            htake2, listSum_append, listSum_cons, listSum_nil, ih (by omega)]
        have hsh : shiftCoord (⟨t, by omega⟩ : Fin (m + 1)) true = ⟨t + 1, by omega⟩ := by
          apply Fin.ext
          change (t + 1) % (m + 1) = t + 1
          exact Nat.mod_eq_of_lt (by omega)
        rw [hsh]
        omega
    have hfull_eq : (List.finRange (m + 1)).take (m + 1) = List.finRange (m + 1) := by
      exact List.take_of_length_le (by simp)
    have hfull : List.finRange (m + 1) =
        (List.finRange (m + 1)).take m ++ [⟨m, Nat.lt_succ_self m⟩] := by
      rw [← hfull_eq, List.take_succ_eq_append_getElem (by simp)]
      simp
    have h0 := haux m (Nat.le_refl m)
    rw [hfull_eq] at h0
    have hsh_m : shiftCoord (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) true = ⟨0, Nat.zero_lt_succ m⟩ := by
      apply Fin.ext
      change (m + 1) % (m + 1) = 0
      exact Nat.mod_self (m + 1)
    have hstep : listSum (List.finRange (m + 1)) (fun a => f (shiftCoord a true)) =
        listSum ((List.finRange (m + 1)).take m ++ [⟨m, Nat.lt_succ_self m⟩])
          (fun a => f (shiftCoord a true)) := by
      rw [← hfull]
    rw [hstep, listSum_append, listSum_cons, listSum_nil, h0, hsh_m]
    omega

theorem listSum_finRange_shift {n : Nat} (pos : Bool) (f : Fin n → Int) :
    listSum (List.finRange n) (fun a => f (shiftCoord a pos)) =
    listSum (List.finRange n) f := by
  cases pos
  · have h := listSum_finRange_shift_true (fun a => f (shiftCoord a false))
    rw [← h]
    apply listSum_congr
    intro a _
    rw [shiftCoord_true_false]
  · exact listSum_finRange_shift_true f

theorem step_vcons_zero {k n : Nat} (a : Fin n) (v : Vert k n) (pos : Bool) :
    step (vcons a v) ⟨0, Nat.zero_lt_succ k⟩ pos = vcons (shiftCoord a pos) v := by
  funext j
  simp only [step, vcons]
  by_cases hj : j.val = 0
  · have hjeq : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
    simp [hjeq]
  · have hjeq : j ≠ ⟨0, Nat.zero_lt_succ k⟩ := fun h => hj (congrArg Fin.val h)
    rw [ite_eq_right (fun h => False.elim (hjeq h))]
    simp [hj]

theorem step_vcons_succ {k n : Nat} (a : Fin n) (v : Vert k n) (i : Fin k) (pos : Bool) :
    step (vcons a v) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ pos = vcons a (step v i pos) := by
  funext j
  simp only [step, vcons]
  by_cases hj : j.val = 0
  · have hjeq : j ≠ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
      intro h; have h1 : j.val = i.val + 1 := congrArg Fin.val h; omega
    simp [hj, hjeq]
  · simp only [hj, ↓reduceDIte]
    by_cases hji : j = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    · have hsub : (⟨j.val - 1, by omega⟩ : Fin k) = i := by
        apply Fin.ext
        have h1 : j.val = i.val + 1 := congrArg Fin.val hji
        change j.val - 1 = i.val
        omega
      simp [hji]
    · have hsub : (⟨j.val - 1, by omega⟩ : Fin k) ≠ i := by
        intro h
        apply hji
        apply Fin.ext
        have h1 : j.val - 1 = i.val := congrArg Fin.val h
        change j.val = i.val + 1
        omega
      simp [hji, hsub]

theorem sumVerts_shift {k n : Nat} (i : Fin k) (pos : Bool) (f : Vert k n → Int) :
    sumVerts (fun v => f (step v i pos)) = sumVerts f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    unfold sumVerts
    simp only [allVerts, listSum_flatMap, listSum_map]
    by_cases hi : i.val = 0
    · have hieq : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi
      subst hieq
      have h1 : listSum (List.finRange n)
          (fun a => listSum (allVerts k n) (fun v => f (step (vcons a v) ⟨0, Nat.zero_lt_succ k⟩ pos))) =
          listSum (List.finRange n)
          (fun a => listSum (allVerts k n) (fun v => f (vcons (shiftCoord a pos) v))) := by
        apply listSum_congr; intro a _
        apply listSum_congr; intro v _
        rw [step_vcons_zero]
      rw [h1]
      exact listSum_finRange_shift pos (fun a => listSum (allVerts k n) (fun v => f (vcons a v)))
    · let i' : Fin k := ⟨i.val - 1, by omega⟩
      have hieq : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := by
        apply Fin.ext; simp [i']; omega
      rw [hieq]
      apply listSum_congr; intro a _
      have h1 : listSum (allVerts k n)
          (fun v => f (step (vcons a v) ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ pos)) =
          listSum (allVerts k n) (fun v => f (vcons a (step v i' pos))) := by
        apply listSum_congr; intro v _
        rw [step_vcons_succ]
      rw [h1]
      exact ih i' (fun v => f (vcons a v))

/-! ## Section 2: 2-Colourings, Edge-Balance, and Exact 4-Cycle Decomposition -/

/-- Boolean indicator as an integer (`true ↦ 1`, `false ↦ 0`). -/
def ind (b : Bool) : Int := if b then 1 else 0

theorem ind_sq (b : Bool) : ind b * ind b = ind b := by
  cases b <;> rfl

theorem ind_add_not (b : Bool) : ind b + ind (!b) = 1 := by
  cases b <;> rfl

/-- Blue indicator (`col v = true`). -/
def isBlue {k n : Nat} (col : Vert k n → Bool) (v : Vert k n) : Int := ind (col v)

/-- Red indicator (`col v = false`). -/
def isRed {k n : Nat} (col : Vert k n → Bool) (v : Vert k n) : Int := ind (!col v)

/-- Indicator that the neighbour `step v i pos` has the same colour as `v`. -/
def sameNbr {k n : Nat} (col : Vert k n → Bool) (v : Vert k n) (i : Fin k) (pos : Bool) : Int :=
  ind (col (step v i pos) == col v)

/-- Same-colour degree of `v` in direction `i` (counting both `-e_i` and `+e_i`). -/
def sameDirDeg {k n : Nat} (col : Vert k n → Bool) (v : Vert k n) (i : Fin k) : Int :=
  sameNbr col v i false + sameNbr col v i true

/-- Total same-colour degree of vertex `v` in `T_n^k`. -/
def sameDeg {k n : Nat} (col : Vert k n → Bool) (v : Vert k n) : Int :=
  listSum (List.finRange k) (fun i => sameDirDeg col v i)

/-- Number of Red vertices and Blue vertices. -/
def nRed {k n : Nat} (col : Vert k n → Bool) : Int := sumVerts (isRed col)
def nBlue {k n : Nat} (col : Vert k n → Bool) : Int := sumVerts (isBlue col)

/-- A 2-colouring is balanced if Red and Blue have the same number of vertices. -/
def IsBalanced {k n : Nat} (col : Vert k n → Bool) : Prop := nRed col = nBlue col

/-- Sums of internal degrees and squared internal degrees over Red and Blue. -/
def rSum {k n : Nat} (col : Vert k n → Bool) : Int :=
  sumVerts (fun v => isRed col v * sameDeg col v)

def bSum {k n : Nat} (col : Vert k n → Bool) : Int :=
  sumVerts (fun v => isBlue col v * sameDeg col v)

def rSqSum {k n : Nat} (col : Vert k n → Bool) : Int :=
  sumVerts (fun v => isRed col v * (sameDeg col v * sameDeg col v))

def bSqSum {k n : Nat} (col : Vert k n → Bool) : Int :=
  sumVerts (fun v => isBlue col v * (sameDeg col v * sameDeg col v))

theorem sameDeg_bounds {k n : Nat} (col : Vert k n → Bool) (v : Vert k n) :
    0 ≤ sameDeg col v ∧ sameDeg col v ≤ 2 * (k : Int) := by
  have h0 : 0 ≤ sameDeg col v := by
    unfold sameDeg
    apply listSum_nonneg
    intro i _
    unfold sameDirDeg sameNbr ind
    cases (col (step v i false) == col v) <;> cases (col (step v i true) == col v) <;> decide
  have h1 : sameDeg col v ≤ 2 * (k : Int) := by
    have hle : listSum (List.finRange k) (fun i => 2 - sameDirDeg col v i) ≥ 0 := by
      apply listSum_nonneg
      intro i _
      unfold sameDirDeg sameNbr ind
      cases (col (step v i false) == col v) <;> cases (col (step v i true) == col v) <;> decide
    rw [listSum_sub, listSum_const, List.length_finRange] at hle
    change 0 ≤ (k : Int) * 2 - sameDeg col v at hle
    omega
  exact ⟨h0, h1⟩

/-! ### Helper lemmas for `sumVerts` and `Fin k` sums -/

theorem sumVerts_add {k n : Nat} (f g : Vert k n → Int) :
    sumVerts (fun v => f v + g v) = sumVerts f + sumVerts g :=
  listSum_add _ f g

theorem sumVerts_sub {k n : Nat} (f g : Vert k n → Int) :
    sumVerts (fun v => f v - g v) = sumVerts f - sumVerts g :=
  listSum_sub _ f g

theorem sumVerts_const_mul {k n : Nat} (c : Int) (f : Vert k n → Int) :
    sumVerts (fun v => c * f v) = c * sumVerts f :=
  listSum_const_mul _ c f

theorem sumVerts_congr {k n : Nat} (f g : Vert k n → Int) (h : ∀ v, f v = g v) :
    sumVerts f = sumVerts g :=
  listSum_congr _ f g (fun v _ => h v)

theorem sumVerts_nonneg {k n : Nat} (f : Vert k n → Int) (h : ∀ v, 0 ≤ f v) :
    0 ≤ sumVerts f :=
  listSum_nonneg _ f (fun v _ => h v)

theorem sumVerts_comm_fin {k n m : Nat} (f : Vert k n → Fin m → Int) :
    sumVerts (fun v => listSum (List.finRange m) (fun i => f v i)) =
    listSum (List.finRange m) (fun i => sumVerts (fun v => f v i)) :=
  listSum_comm _ _ f

theorem listSum_finRange_eq {k : Nat} (i : Fin k) (f : Fin k → Int) :
    listSum (List.finRange k) (fun j => if i.val = j.val then f j else 0) = f i := by
  have haux : ∀ (l : List (Fin k)),
      (i ∈ l → l.Nodup → listSum l (fun j => if i.val = j.val then f j else 0) = f i) ∧
      (i ∉ l → listSum l (fun j => if i.val = j.val then f j else 0) = 0) := by
    intro l
    induction l with
    | nil =>
      exact ⟨fun h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
    | cons a t ih =>
      constructor
      · intro hmem hnd
        rw [listSum_cons]
        have ⟨ha_not_mem, ht_nd⟩ := List.nodup_cons.mp hnd
        by_cases hia : i = a
        · subst hia
          simp only [ite_true]
          rw [ih.2 ha_not_mem]
          omega
        · have hne : i.val ≠ a.val := fun hv => hia (Fin.ext hv)
          rw [ite_eq_right (fun h => False.elim (hne h))]
          have ht_mem : i ∈ t := by
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact False.elim (hia rfl)
            · exact ht
          rw [ih.1 ht_mem ht_nd]
          omega
      · intro hnot
        rw [listSum_cons]
        have hia : i ≠ a := fun h => hnot (h ▸ List.Mem.head _)
        have hne : i.val ≠ a.val := fun hv => hia (Fin.ext hv)
        have ht_not : i ∉ t := fun h => hnot (List.Mem.tail _ h)
        rw [ite_eq_right (fun h => False.elim (hne h)), ih.2 ht_not]
        omega
  exact (haux (List.finRange k)).1 (List.mem_finRange i) (List.nodup_finRange k)

/-- Exact expansion of `(∑_{i ∈ Fin k} g i)^2` into diagonal and strictly ordered pairs. -/
theorem sq_listSum_finRange {k : Nat} (g : Fin k → Int) :
    listSum (List.finRange k) g * listSum (List.finRange k) g =
    listSum (List.finRange k) (fun i => g i * g i) +
    2 * listSum (List.finRange k) (fun i =>
      listSum (List.finRange k) (fun j => if i.val < j.val then g i * g j else 0)) := by
  have hprod : listSum (List.finRange k) g * listSum (List.finRange k) g =
      listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => g i * g j)) := by
    have h1 : listSum (List.finRange k) (fun i => g i * listSum (List.finRange k) g) =
        listSum (List.finRange k) g * listSum (List.finRange k) g := by
      have hcomm : listSum (List.finRange k) (fun i => g i * listSum (List.finRange k) g) =
          listSum (List.finRange k) (fun i => listSum (List.finRange k) g * g i) :=
        listSum_congr _ _ _ (fun i _ => Int.mul_comm _ _)
      rw [hcomm, listSum_const_mul, Int.mul_comm]
    rw [← h1]
    apply listSum_congr
    intro i _
    rw [listSum_const_mul]
  rw [hprod]
  have hsplit : ∀ (i j : Fin k),
      g i * g j =
      (if i.val = j.val then g i * g j else 0) +
      ((if i.val < j.val then g i * g j else 0) +
       (if j.val < i.val then g i * g j else 0)) := by
    intro i j
    by_cases h1 : i.val = j.val
    · have h2 : ¬(i.val < j.val) := by omega
      have h3 : ¬(j.val < i.val) := by omega
      simp [h1]
    · by_cases h2 : i.val < j.val
      · have h3 : ¬(j.val < i.val) := by omega
        simp [h1, h2, h3]
      · have h3 : j.val < i.val := by omega
        simp [h1, h2, h3]
  have hrew : listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => g i * g j)) =
      listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val = j.val then g i * g j else 0)) +
      (listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val < j.val then g i * g j else 0)) +
       listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if j.val < i.val then g i * g j else 0))) := by
    rw [← listSum_add, ← listSum_add]
    apply listSum_congr; intro i _
    rw [← listSum_add, ← listSum_add]
    apply listSum_congr; intro j _
    exact hsplit i j
  rw [hrew]
  have hdiag : listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val = j.val then g i * g j else 0)) =
      listSum (List.finRange k) (fun i => g i * g i) := by
    apply listSum_congr; intro i _
    exact listSum_finRange_eq i (fun j => g i * g j)
  have hsym : listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if j.val < i.val then g i * g j else 0)) =
      listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val < j.val then g i * g j else 0)) := by
    rw [listSum_comm]
    apply listSum_congr; intro i _
    apply listSum_congr; intro j _
    by_cases h : i.val < j.val
    · simp [h, Int.mul_comm]
    · simp [h]
  rw [hdiag, hsym]
  omega

/-- Edge-balance identity: for any balanced 2-colouring of `T_n^k`, `rSum col = bSum col`. -/
theorem edge_balance {k n : Nat} (col : Vert k n → Bool) (hbal : IsBalanced col) :
    rSum col = bSum col := by
  -- Cross edges from Red to Blue equal cross edges from Blue to Red
  let crossR := sumVerts (fun v => listSum (List.finRange k) (fun i =>
    isRed col v * (isBlue col (step v i false) + isBlue col (step v i true))))
  let crossB := sumVerts (fun v => listSum (List.finRange k) (fun i =>
    isBlue col v * (isRed col (step v i false) + isRed col (step v i true))))
  have hcross : crossR = crossB := by
    dsimp only [crossR, crossB]
    rw [sumVerts_comm_fin, sumVerts_comm_fin]
    apply listSum_congr; intro i _
    have hpair : ∀ pos : Bool,
        sumVerts (fun v => isRed col v * isBlue col (step v i pos)) =
        sumVerts (fun v => isBlue col v * isRed col (step v i (!pos))) := by
      intro pos
      rw [← sumVerts_shift i (!pos)]
      apply sumVerts_congr; intro v
      have hst : step (step v i (!pos)) i pos = v := by
        cases pos
        · exact step_true_false v i
        · exact step_false_true v i
      rw [hst, Int.mul_comm]
    have h1 : sumVerts (fun v => isRed col v * (isBlue col (step v i false) + isBlue col (step v i true))) =
        sumVerts (fun v => isRed col v * isBlue col (step v i false)) +
        sumVerts (fun v => isRed col v * isBlue col (step v i true)) := by
      rw [← sumVerts_add]
      apply sumVerts_congr; intro v; exact Int.mul_add _ _ _
    have h2 : sumVerts (fun v => isBlue col v * (isRed col (step v i false) + isRed col (step v i true))) =
        sumVerts (fun v => isBlue col v * isRed col (step v i false)) +
        sumVerts (fun v => isBlue col v * isRed col (step v i true)) := by
      rw [← sumVerts_add]
      apply sumVerts_congr; intro v; exact Int.mul_add _ _ _
    rw [h1, h2, hpair false, hpair true]
    simp only [Bool.not_false, Bool.not_true]
    omega
  have hr_tot : rSum col + crossR = 2 * (k : Int) * nRed col := by
    dsimp only [rSum, crossR, nRed]
    rw [← sumVerts_add]
    have hpt : ∀ v, isRed col v * sameDeg col v +
        listSum (List.finRange k) (fun i => isRed col v * (isBlue col (step v i false) + isBlue col (step v i true))) =
        2 * (k : Int) * isRed col v := by
      intro v
      unfold sameDeg
      rw [← listSum_const_mul, ← listSum_add]
      have hdir : listSum (List.finRange k) (fun i =>
          isRed col v * sameDirDeg col v i + isRed col v * (isBlue col (step v i false) + isBlue col (step v i true))) =
          listSum (List.finRange k) (fun _ => 2 * isRed col v) := by
        apply listSum_congr; intro i _
        unfold isRed isBlue sameDirDeg sameNbr ind
        cases col v <;> cases col (step v i false) <;> cases col (step v i true) <;> decide
      rw [hdir, listSum_const, List.length_finRange]
      have : (k : Int) * (2 * isRed col v) = 2 * (k : Int) * isRed col v := by
        rw [← Int.mul_assoc, Int.mul_comm (k : Int) 2]
      exact this
    rw [sumVerts_congr _ _ hpt, sumVerts_const_mul]
  have hb_tot : bSum col + crossB = 2 * (k : Int) * nBlue col := by
    dsimp only [bSum, crossB, nBlue]
    rw [← sumVerts_add]
    have hpt : ∀ v, isBlue col v * sameDeg col v +
        listSum (List.finRange k) (fun i => isBlue col v * (isRed col (step v i false) + isRed col (step v i true))) =
        2 * (k : Int) * isBlue col v := by
      intro v
      unfold sameDeg
      rw [← listSum_const_mul, ← listSum_add]
      have hdir : listSum (List.finRange k) (fun i =>
          isBlue col v * sameDirDeg col v i + isBlue col v * (isRed col (step v i false) + isRed col (step v i true))) =
          listSum (List.finRange k) (fun _ => 2 * isBlue col v) := by
        apply listSum_congr; intro i _
        unfold isRed isBlue sameDirDeg sameNbr ind
        cases col v <;> cases col (step v i false) <;> cases col (step v i true) <;> decide
      rw [hdir, listSum_const, List.length_finRange]
      have : (k : Int) * (2 * isBlue col v) = 2 * (k : Int) * isBlue col v := by
        rw [← Int.mul_assoc, Int.mul_comm (k : Int) 2]
      exact this
    rw [sumVerts_congr _ _ hpt, sumVerts_const_mul]
  unfold IsBalanced at hbal
  rw [hbal, hcross] at hr_tot
  omega

/-! ### Exact 1D + 4-Cycle Decomposition of `Δ(col)` -/

/-- The key quadratic form `Δ(col) = ∑_{v ∈ B} 2 b(v)(b(v) - k) + ∑_{v ∈ R} r(v)(2k - r(v))`. -/
def deltaVal {k n : Nat} (col : Vert k n → Bool) : Int :=
  2 * bSqSum col - 2 * (k : Int) * bSum col + 2 * (k : Int) * rSum col - rSqSum col

/-- Local 1D contribution along direction `i` at vertex `v` (pointwise nonnegative!). -/
def local1D {k n : Nat} (col : Vert k n → Bool) (i : Fin k) (v : Vert k n) : Int :=
  4 * ind (col (step v i false) && col v && col (step v i true)) +
  2 * ind (col (step v i false) && !(col v) && !(col (step v i true)))

theorem local1D_nonneg {k n : Nat} (col : Vert k n → Bool) (i : Fin k) (v : Vert k n) :
    0 ≤ local1D col i v := by
  unfold local1D ind
  cases col (step v i false) <;> cases col v <;> cases col (step v i true) <;> decide

/-- Local 4-cycle contribution `f(Q)` on a 4-tuple of colours `(c0, c1, c2, c3)` in cyclic order. -/
def squareScore (c0 c1 c2 c3 : Bool) : Int :=
  let bCorners := ind (c3 && c0 && c1) + ind (c0 && c1 && c2) + ind (c1 && c2 && c3) + ind (c2 && c3 && c0)
  let bEdges   := ind (c0 && c1) + ind (c1 && c2) + ind (c2 && c3) + ind (c3 && c0)
  let rEdges   := ind (!c0 && !c1) + ind (!c1 && !c2) + ind (!c2 && !c3) + ind (!c3 && !c0)
  let rCorners := ind (!c3 && !c0 && !c1) + ind (!c0 && !c1 && !c2) + ind (!c1 && !c2 && !c3) + ind (!c2 && !c3 && !c0)
  4 * bCorners - 2 * bEdges + 2 * rEdges - 2 * rCorners

/-- Pointwise nonnegativity of `squareScore` on all 16 colourings of a 4-cycle. -/
theorem squareScore_nonneg (c0 c1 c2 c3 : Bool) : 0 ≤ squareScore c0 c1 c2 c3 := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> decide

/-- Score of the canonical 4-cycle `(v, v+e_i, v+e_i+e_j, v+e_j)`. -/
def localSquare {k n : Nat} (col : Vert k n → Bool) (i j : Fin k) (v : Vert k n) : Int :=
  squareScore
    (col v)
    (col (step v i true))
    (col (step (step v i true) j true))
    (col (step v j true))

/-- Total 1D term + total 4-cycle term. -/
def decompRHS {k n : Nat} (col : Vert k n → Bool) : Int :=
  listSum (List.finRange k) (fun i => sumVerts (local1D col i)) +
  listSum (List.finRange k) (fun i =>
    listSum (List.finRange k) (fun j =>
      if i.val < j.val then sumVerts (localSquare col i j) else 0))

theorem decompRHS_nonneg {k n : Nat} (col : Vert k n → Bool) : 0 ≤ decompRHS col := by
  unfold decompRHS
  have h1 : 0 ≤ listSum (List.finRange k) (fun i => sumVerts (local1D col i)) := by
    apply listSum_nonneg; intro i _
    exact sumVerts_nonneg _ (local1D_nonneg col i)
  have h2 : 0 ≤ listSum (List.finRange k) (fun i =>
      listSum (List.finRange k) (fun j =>
        if i.val < j.val then sumVerts (localSquare col i j) else 0)) := by
    apply listSum_nonneg; intro i _
    apply listSum_nonneg; intro j _
    by_cases h : i.val < j.val
    · simp only [h, ite_true]
      exact sumVerts_nonneg _ (fun v => squareScore_nonneg _ _ _ _)
    · simp only [h, ite_false]; omega
  omega

/-- Auxiliary: sum over `i < j` of `a i + a j` equals `(k - 1) * ∑_i a i`. -/
theorem sum_pairs_add {k : Nat} (a : Fin k → Int) :
    listSum (List.finRange k) (fun i =>
      listSum (List.finRange k) (fun j => if i.val < j.val then a i + a j else 0)) =
    ((k : Int) - 1) * listSum (List.finRange k) a := by
  have h1 : listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => a i)) =
      (k : Int) * listSum (List.finRange k) a := by
    have hinner : ∀ i, listSum (List.finRange k) (fun _ : Fin k => a i) = (k : Int) * a i := by
      intro i; rw [listSum_const, List.length_finRange]
    rw [listSum_congr _ _ _ (fun i _ => hinner i), listSum_const_mul]
  have h2 : listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => a i)) =
      listSum (List.finRange k) a +
      listSum (List.finRange k) (fun i =>
        listSum (List.finRange k) (fun j => if i.val < j.val then a i + a j else 0)) := by
    have hsplit : ∀ (i j : Fin k),
        a i = (if i.val = j.val then a i else 0) +
              ((if i.val < j.val then a i else 0) + (if j.val < i.val then a i else 0)) := by
      intro i j
      by_cases h1 : i.val = j.val
      · have h2 : ¬(i.val < j.val) := by omega
        have h3 : ¬(j.val < i.val) := by omega
        simp [h1]
      · by_cases h2 : i.val < j.val
        · have h3 : ¬(j.val < i.val) := by omega
          simp [h1, h2, h3]
        · have h3 : j.val < i.val := by omega
          simp [h1, h2, h3]
    have hrew : listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => a i)) =
        listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val = j.val then a i else 0)) +
        (listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val < j.val then a i else 0)) +
         listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if j.val < i.val then a i else 0))) := by
      rw [← listSum_add, ← listSum_add]
      apply listSum_congr; intro i _
      rw [← listSum_add, ← listSum_add]
      apply listSum_congr; intro j _
      exact hsplit i j
    rw [hrew]
    have hdiag : listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val = j.val then a i else 0)) =
        listSum (List.finRange k) a := by
      apply listSum_congr; intro i _
      exact listSum_finRange_eq i (fun _ => a i)
    have hswap : listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if j.val < i.val then a i else 0)) =
        listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val < j.val then a j else 0)) := by
      rw [listSum_comm]
    rw [hdiag, hswap, ← listSum_add]
    congr 1
    apply listSum_congr; intro i _
    rw [← listSum_add]
    apply listSum_congr; intro j _
    by_cases h : i.val < j.val <;> simp [h]
  rw [h1] at h2
  have hmul : ((k : Int) - 1) * listSum (List.finRange k) a =
      (k : Int) * listSum (List.finRange k) a - listSum (List.finRange k) a := by
    rw [Int.sub_mul, Int.one_mul]
  omega

/-- Auxiliary: for a single direction `i`, blue/red edge counts are shift-symmetric. -/
def dirBlueEdge {k n : Nat} (col : Vert k n → Bool) (i : Fin k) : Int :=
  sumVerts (fun v => ind (col v && col (step v i true)))

def dirRedEdge {k n : Nat} (col : Vert k n → Bool) (i : Fin k) : Int :=
  sumVerts (fun v => ind (!col v && !col (step v i true)))

def dirBlue3Path {k n : Nat} (col : Vert k n → Bool) (i : Fin k) : Int :=
  sumVerts (fun v => ind (col (step v i false) && col v && col (step v i true)))

def dirRed3Path {k n : Nat} (col : Vert k n → Bool) (i : Fin k) : Int :=
  sumVerts (fun v => ind (!col (step v i false) && !col v && !col (step v i true)))

theorem sumVerts_blue_sameDirDeg {k n : Nat} (col : Vert k n → Bool) (i : Fin k) :
    sumVerts (fun v => isBlue col v * sameDirDeg col v i) = 2 * dirBlueEdge col i := by
  have h1 : sumVerts (fun v => isBlue col v * sameDirDeg col v i) =
      sumVerts (fun v => ind (col v && col (step v i false))) +
      sumVerts (fun v => ind (col v && col (step v i true))) := by
    rw [← sumVerts_add]
    apply sumVerts_congr; intro v
    unfold isBlue sameDirDeg sameNbr ind
    cases col v <;> cases col (step v i false) <;> cases col (step v i true) <;> decide
  have h2 : sumVerts (fun v => ind (col v && col (step v i false))) = dirBlueEdge col i := by
    unfold dirBlueEdge
    rw [← sumVerts_shift i true]
    apply sumVerts_congr; intro v
    rw [step_true_false, Bool.and_comm]
  rw [h1, h2]
  unfold dirBlueEdge
  omega

theorem sumVerts_red_sameDirDeg {k n : Nat} (col : Vert k n → Bool) (i : Fin k) :
    sumVerts (fun v => isRed col v * sameDirDeg col v i) = 2 * dirRedEdge col i := by
  have h1 : sumVerts (fun v => isRed col v * sameDirDeg col v i) =
      sumVerts (fun v => ind (!col v && !col (step v i false))) +
      sumVerts (fun v => ind (!col v && !col (step v i true))) := by
    rw [← sumVerts_add]
    apply sumVerts_congr; intro v
    unfold isRed sameDirDeg sameNbr ind
    cases col v <;> cases col (step v i false) <;> cases col (step v i true) <;> decide
  have h2 : sumVerts (fun v => ind (!col v && !col (step v i false))) = dirRedEdge col i := by
    unfold dirRedEdge
    rw [← sumVerts_shift i true]
    apply sumVerts_congr; intro v
    rw [step_true_false, Bool.and_comm]
  rw [h1, h2]
  unfold dirRedEdge
  omega

theorem sumVerts_blue_sameDirDeg_sq {k n : Nat} (col : Vert k n → Bool) (i : Fin k) :
    sumVerts (fun v => isBlue col v * (sameDirDeg col v i * sameDirDeg col v i)) =
    2 * dirBlueEdge col i + 2 * dirBlue3Path col i := by
  have hpt : ∀ v, isBlue col v * (sameDirDeg col v i * sameDirDeg col v i) =
      isBlue col v * sameDirDeg col v i +
      2 * ind (col (step v i false) && col v && col (step v i true)) := by
    intro v
    unfold isBlue sameDirDeg sameNbr ind
    cases col v <;> cases col (step v i false) <;> cases col (step v i true) <;> decide
  rw [sumVerts_congr _ _ hpt, sumVerts_add, sumVerts_const_mul, sumVerts_blue_sameDirDeg]
  rfl

theorem sumVerts_red_sameDirDeg_sq {k n : Nat} (col : Vert k n → Bool) (i : Fin k) :
    sumVerts (fun v => isRed col v * (sameDirDeg col v i * sameDirDeg col v i)) =
    2 * dirRedEdge col i + 2 * dirRed3Path col i := by
  have hpt : ∀ v, isRed col v * (sameDirDeg col v i * sameDirDeg col v i) =
      isRed col v * sameDirDeg col v i +
      2 * ind (!col (step v i false) && !col v && !col (step v i true)) := by
    intro v
    unfold isRed sameDirDeg sameNbr ind
    cases col v <;> cases col (step v i false) <;> cases col (step v i true) <;> decide
  rw [sumVerts_congr _ _ hpt, sumVerts_add, sumVerts_const_mul, sumVerts_red_sameDirDeg]
  rfl

theorem sumVerts_local1D {k n : Nat} (col : Vert k n → Bool) (i : Fin k) :
    sumVerts (local1D col i) = 4 * dirBlue3Path col i + 2 * (dirRedEdge col i - dirRed3Path col i) := by
  unfold local1D
  rw [sumVerts_add, sumVerts_const_mul, sumVerts_const_mul]
  have hred : sumVerts (fun v => ind (col (step v i false) && !col v && !col (step v i true))) =
      dirRedEdge col i - dirRed3Path col i := by
    unfold dirRedEdge dirRed3Path
    rw [← sumVerts_sub]
    apply sumVerts_congr; intro v
    unfold ind
    cases col (step v i false) <;> cases col v <;> cases col (step v i true) <;> decide
  rw [hred]
  rfl

/-- Shift-alignment of the 4 orthogonal corners in directions `(i, j)` onto canonical squares. -/
theorem sumVerts_localSquare {k n : Nat} (col : Vert k n → Bool) (i j : Fin k) (hij : i ≠ j) :
    sumVerts (localSquare col i j) =
    4 * sumVerts (fun v => isBlue col v * (sameDirDeg col v i * sameDirDeg col v j)) -
    2 * sumVerts (fun v => isRed col v * (sameDirDeg col v i * sameDirDeg col v j)) -
    4 * (dirBlueEdge col i + dirBlueEdge col j) +
    4 * (dirRedEdge col i + dirRedEdge col j) := by
  -- Helper: each of the 4 corners of Q(v, i, j) shifts to one of the 4 (b1, b2) corners at v
  have hbc : sumVerts (fun v =>
      ind (col (step v j true) && col v && col (step v i true)) +
      ind (col v && col (step v i true) && col (step (step v i true) j true)) +
      ind (col (step v i true) && col (step (step v i true) j true) && col (step v j true)) +
      ind (col (step (step v i true) j true) && col (step v j true) && col v)) =
      sumVerts (fun v => isBlue col v * (sameDirDeg col v i * sameDirDeg col v j)) := by
    have hrhs : sumVerts (fun v => isBlue col v * (sameDirDeg col v i * sameDirDeg col v j)) =
        sumVerts (fun v =>
          ind (col (step v j true) && col v && col (step v i true)) +
          ind (col (step v i false) && col v && col (step v j true)) +
          ind (col (step v j false) && col v && col (step v i false)) +
          ind (col (step v i true) && col v && col (step v j false))) := by
      apply sumVerts_congr; intro v
      unfold isBlue sameDirDeg sameNbr ind
      cases col v <;> cases col (step v i false) <;> cases col (step v i true) <;>
        cases col (step v j false) <;> cases col (step v j true) <;> decide
    rw [hrhs, sumVerts_add, sumVerts_add, sumVerts_add, sumVerts_add, sumVerts_add, sumVerts_add]
    have hc1 : sumVerts (fun v => ind (col v && col (step v i true) && col (step (step v i true) j true))) =
        sumVerts (fun v => ind (col (step v i false) && col v && col (step v j true))) := by
      rw [← sumVerts_shift i false]
      apply sumVerts_congr; intro v
      rw [step_false_true]
    have hc2 : sumVerts (fun v => ind (col (step v i true) && col (step (step v i true) j true) && col (step v j true))) =
        sumVerts (fun v => ind (col (step v j false) && col v && col (step v i false))) := by
      rw [← sumVerts_shift i false, ← sumVerts_shift j false]
      apply sumVerts_congr; intro v
      have hstep1 : step (step (step v j false) i false) i true = step v j false := by rw [step_false_true]
      have hstep3 : step (step (step v j false) i false) j true = step v i false := by
        rw [step_comm _ j i (Ne.symm hij), step_false_true]
      rw [hstep1, step_false_true, hstep3]
    have hc3 : sumVerts (fun v => ind (col (step (step v i true) j true) && col (step v j true) && col v)) =
        sumVerts (fun v => ind (col (step v i true) && col v && col (step v j false))) := by
      rw [← sumVerts_shift j false]
      apply sumVerts_congr; intro v
      have hstep1 : step (step (step v j false) i true) j true = step v i true := by
        rw [step_comm _ j i (Ne.symm hij), step_false_true]
      have hstep2 : step (step v j false) j true = v := by rw [step_false_true]
      rw [hstep1, hstep2]
    rw [hc1, hc2, hc3]
  have hrc : sumVerts (fun v =>
      ind (!col (step v j true) && !col v && !col (step v i true)) +
      ind (!col v && !col (step v i true) && !col (step (step v i true) j true)) +
      ind (!col (step v i true) && !col (step (step v i true) j true) && !col (step v j true)) +
      ind (!col (step (step v i true) j true) && !col (step v j true) && !col v)) =
      sumVerts (fun v => isRed col v * (sameDirDeg col v i * sameDirDeg col v j)) := by
    have hrhs : sumVerts (fun v => isRed col v * (sameDirDeg col v i * sameDirDeg col v j)) =
        sumVerts (fun v =>
          ind (!col (step v j true) && !col v && !col (step v i true)) +
          ind (!col (step v i false) && !col v && !col (step v j true)) +
          ind (!col (step v j false) && !col v && !col (step v i false)) +
          ind (!col (step v i true) && !col v && !col (step v j false))) := by
      apply sumVerts_congr; intro v
      unfold isRed sameDirDeg sameNbr ind
      cases col v <;> cases col (step v i false) <;> cases col (step v i true) <;>
        cases col (step v j false) <;> cases col (step v j true) <;> decide
    rw [hrhs, sumVerts_add, sumVerts_add, sumVerts_add, sumVerts_add, sumVerts_add, sumVerts_add]
    have hc1 : sumVerts (fun v => ind (!col v && !col (step v i true) && !col (step (step v i true) j true))) =
        sumVerts (fun v => ind (!col (step v i false) && !col v && !col (step v j true))) := by
      rw [← sumVerts_shift i false]
      apply sumVerts_congr; intro v
      rw [step_false_true]
    have hc2 : sumVerts (fun v => ind (!col (step v i true) && !col (step (step v i true) j true) && !col (step v j true))) =
        sumVerts (fun v => ind (!col (step v j false) && !col v && !col (step v i false))) := by
      rw [← sumVerts_shift i false, ← sumVerts_shift j false]
      apply sumVerts_congr; intro v
      have hstep1 : step (step (step v j false) i false) i true = step v j false := by rw [step_false_true]
      have hstep3 : step (step (step v j false) i false) j true = step v i false := by
        rw [step_comm _ j i (Ne.symm hij), step_false_true]
      rw [hstep1, step_false_true, hstep3]
    have hc3 : sumVerts (fun v => ind (!col (step (step v i true) j true) && !col (step v j true) && !col v)) =
        sumVerts (fun v => ind (!col (step v i true) && !col v && !col (step v j false))) := by
      rw [← sumVerts_shift j false]
      apply sumVerts_congr; intro v
      have hstep1 : step (step (step v j false) i true) j true = step v i true := by
        rw [step_comm _ j i (Ne.symm hij), step_false_true]
      have hstep2 : step (step v j false) j true = v := by rw [step_false_true]
      rw [hstep1, hstep2]
    rw [hc1, hc2, hc3]
  have hbe : sumVerts (fun v =>
      ind (col v && col (step v i true)) +
      ind (col (step v i true) && col (step (step v i true) j true)) +
      ind (col (step (step v i true) j true) && col (step v j true)) +
      ind (col (step v j true) && col v)) =
      2 * (dirBlueEdge col i + dirBlueEdge col j) := by
    rw [sumVerts_add, sumVerts_add, sumVerts_add]
    have he1 : sumVerts (fun v => ind (col (step v i true) && col (step (step v i true) j true))) =
        dirBlueEdge col j := by
      unfold dirBlueEdge
      rw [← sumVerts_shift i false]
      apply sumVerts_congr; intro v
      rw [step_false_true]
    have he2 : sumVerts (fun v => ind (col (step (step v i true) j true) && col (step v j true))) =
        dirBlueEdge col i := by
      unfold dirBlueEdge
      rw [← sumVerts_shift j false]
      apply sumVerts_congr; intro v
      rw [step_comm _ j i (Ne.symm hij), step_false_true, step_false_true, Bool.and_comm]
    have he3 : sumVerts (fun v => ind (col (step v j true) && col v)) = dirBlueEdge col j := by
      unfold dirBlueEdge
      apply sumVerts_congr; intro v
      rw [Bool.and_comm]
    rw [he1, he2, he3]
    unfold dirBlueEdge
    omega
  have hre : sumVerts (fun v =>
      ind (!col v && !col (step v i true)) +
      ind (!col (step v i true) && !col (step (step v i true) j true)) +
      ind (!col (step (step v i true) j true) && !col (step v j true)) +
      ind (!col (step v j true) && !col v)) =
      2 * (dirRedEdge col i + dirRedEdge col j) := by
    rw [sumVerts_add, sumVerts_add, sumVerts_add]
    have he1 : sumVerts (fun v => ind (!col (step v i true) && !col (step (step v i true) j true))) =
        dirRedEdge col j := by
      unfold dirRedEdge
      rw [← sumVerts_shift i false]
      apply sumVerts_congr; intro v
      rw [step_false_true]
    have he2 : sumVerts (fun v => ind (!col (step (step v i true) j true) && !col (step v j true))) =
        dirRedEdge col i := by
      unfold dirRedEdge
      rw [← sumVerts_shift j false]
      apply sumVerts_congr; intro v
      rw [step_comm _ j i (Ne.symm hij), step_false_true, step_false_true, Bool.and_comm]
    have he3 : sumVerts (fun v => ind (!col (step v j true) && !col v)) = dirRedEdge col j := by
      unfold dirRedEdge
      apply sumVerts_congr; intro v
      rw [Bool.and_comm]
    rw [he1, he2, he3]
    unfold dirRedEdge
    omega
  unfold localSquare squareScore
  simp only []
  rw [sumVerts_sub, sumVerts_add, sumVerts_sub,
      sumVerts_const_mul, sumVerts_const_mul, sumVerts_const_mul, sumVerts_const_mul,
      hbc, hbe, hre, hrc]
  omega

/-- **Exact 1D + 4-Cycle Decomposition Identity** (for all `k, n` and all 2-colourings `col`):
`Δ(col) = ∑_i Δ_1D(col, i) + ∑_{i < j} ∑_v f_Q(col, v, i, j)`. -/
theorem deltaVal_eq_decompRHS {k n : Nat} (col : Vert k n → Bool) :
    deltaVal col = decompRHS col := by
  -- Express bSum, rSum, bSqSum, rSqSum in terms of direction sums and pair sums
  have hbSum : bSum col = 2 * listSum (List.finRange k) (dirBlueEdge col) := by
    unfold bSum sameDeg
    have h1 : sumVerts (fun v => isBlue col v * listSum (List.finRange k) (fun i => sameDirDeg col v i)) =
        sumVerts (fun v => listSum (List.finRange k) (fun i => isBlue col v * sameDirDeg col v i)) := by
      apply sumVerts_congr; intro v; rw [listSum_const_mul]
    rw [h1, sumVerts_comm_fin]
    rw [listSum_congr _ _ _ (fun i _ => sumVerts_blue_sameDirDeg col i), listSum_const_mul]
  have hrSum : rSum col = 2 * listSum (List.finRange k) (dirRedEdge col) := by
    unfold rSum sameDeg
    have h1 : sumVerts (fun v => isRed col v * listSum (List.finRange k) (fun i => sameDirDeg col v i)) =
        sumVerts (fun v => listSum (List.finRange k) (fun i => isRed col v * sameDirDeg col v i)) := by
      apply sumVerts_congr; intro v; rw [listSum_const_mul]
    rw [h1, sumVerts_comm_fin]
    rw [listSum_congr _ _ _ (fun i _ => sumVerts_red_sameDirDeg col i), listSum_const_mul]
  let bPairs := listSum (List.finRange k) (fun i =>
    listSum (List.finRange k) (fun j =>
      if i.val < j.val then sumVerts (fun v => isBlue col v * (sameDirDeg col v i * sameDirDeg col v j)) else 0))
  let rPairs := listSum (List.finRange k) (fun i =>
    listSum (List.finRange k) (fun j =>
      if i.val < j.val then sumVerts (fun v => isRed col v * (sameDirDeg col v i * sameDirDeg col v j)) else 0))
  have hbSq : bSqSum col =
      2 * listSum (List.finRange k) (dirBlueEdge col) +
      2 * listSum (List.finRange k) (dirBlue3Path col) +
      2 * bPairs := by
    unfold bSqSum sameDeg
    have hpt : ∀ v, isBlue col v * (listSum (List.finRange k) (sameDirDeg col v) * listSum (List.finRange k) (sameDirDeg col v)) =
        listSum (List.finRange k) (fun i => isBlue col v * (sameDirDeg col v i * sameDirDeg col v i)) +
        2 * listSum (List.finRange k) (fun i =>
          listSum (List.finRange k) (fun j =>
            if i.val < j.val then isBlue col v * (sameDirDeg col v i * sameDirDeg col v j) else 0)) := by
      intro v
      rw [sq_listSum_finRange, Int.mul_add, ← listSum_const_mul]
      congr 1
      have hswap : isBlue col v * (2 * listSum (List.finRange k) (fun i =>
            listSum (List.finRange k) (fun j => if i.val < j.val then sameDirDeg col v i * sameDirDeg col v j else 0))) =
          2 * (isBlue col v * listSum (List.finRange k) (fun i =>
            listSum (List.finRange k) (fun j => if i.val < j.val then sameDirDeg col v i * sameDirDeg col v j else 0))) := by
        rw [← Int.mul_assoc, Int.mul_comm (isBlue col v) 2, Int.mul_assoc]
      rw [hswap]; congr 1
      rw [← listSum_const_mul]
      apply listSum_congr; intro i _
      rw [← listSum_const_mul]
      apply listSum_congr; intro j _
      by_cases h : i.val < j.val <;> simp [h]
    rw [sumVerts_congr _ _ hpt, sumVerts_add, sumVerts_const_mul, sumVerts_comm_fin]
    have hdiag : listSum (List.finRange k) (fun i => sumVerts (fun v => isBlue col v * (sameDirDeg col v i * sameDirDeg col v i))) =
        2 * listSum (List.finRange k) (dirBlueEdge col) + 2 * listSum (List.finRange k) (dirBlue3Path col) := by
      rw [listSum_congr _ _ _ (fun i _ => sumVerts_blue_sameDirDeg_sq col i),
          listSum_add, listSum_const_mul, listSum_const_mul]
    have hoff : sumVerts (fun v => listSum (List.finRange k) (fun i =>
          listSum (List.finRange k) (fun j =>
            if i.val < j.val then isBlue col v * (sameDirDeg col v i * sameDirDeg col v j) else 0))) = bPairs := by
      rw [sumVerts_comm_fin]
      apply listSum_congr; intro i _
      rw [sumVerts_comm_fin]
      apply listSum_congr; intro j _
      by_cases h : i.val < j.val
      · simp [h]
      · simp only [h, ite_false]
        unfold sumVerts; rw [listSum_const]; simp
    rw [hdiag, hoff]
  have hrSq : rSqSum col =
      2 * listSum (List.finRange k) (dirRedEdge col) +
      2 * listSum (List.finRange k) (dirRed3Path col) +
      2 * rPairs := by
    unfold rSqSum sameDeg
    have hpt : ∀ v, isRed col v * (listSum (List.finRange k) (sameDirDeg col v) * listSum (List.finRange k) (sameDirDeg col v)) =
        listSum (List.finRange k) (fun i => isRed col v * (sameDirDeg col v i * sameDirDeg col v i)) +
        2 * listSum (List.finRange k) (fun i =>
          listSum (List.finRange k) (fun j =>
            if i.val < j.val then isRed col v * (sameDirDeg col v i * sameDirDeg col v j) else 0)) := by
      intro v
      rw [sq_listSum_finRange, Int.mul_add, ← listSum_const_mul]
      congr 1
      have hswap : isRed col v * (2 * listSum (List.finRange k) (fun i =>
            listSum (List.finRange k) (fun j => if i.val < j.val then sameDirDeg col v i * sameDirDeg col v j else 0))) =
          2 * (isRed col v * listSum (List.finRange k) (fun i =>
            listSum (List.finRange k) (fun j => if i.val < j.val then sameDirDeg col v i * sameDirDeg col v j else 0))) := by
        rw [← Int.mul_assoc, Int.mul_comm (isRed col v) 2, Int.mul_assoc]
      rw [hswap]; congr 1
      rw [← listSum_const_mul]
      apply listSum_congr; intro i _
      rw [← listSum_const_mul]
      apply listSum_congr; intro j _
      by_cases h : i.val < j.val <;> simp [h]
    rw [sumVerts_congr _ _ hpt, sumVerts_add, sumVerts_const_mul, sumVerts_comm_fin]
    have hdiag : listSum (List.finRange k) (fun i => sumVerts (fun v => isRed col v * (sameDirDeg col v i * sameDirDeg col v i))) =
        2 * listSum (List.finRange k) (dirRedEdge col) + 2 * listSum (List.finRange k) (dirRed3Path col) := by
      rw [listSum_congr _ _ _ (fun i _ => sumVerts_red_sameDirDeg_sq col i),
          listSum_add, listSum_const_mul, listSum_const_mul]
    have hoff : sumVerts (fun v => listSum (List.finRange k) (fun i =>
          listSum (List.finRange k) (fun j =>
            if i.val < j.val then isRed col v * (sameDirDeg col v i * sameDirDeg col v j) else 0))) = rPairs := by
      rw [sumVerts_comm_fin]
      apply listSum_congr; intro i _
      rw [sumVerts_comm_fin]
      apply listSum_congr; intro j _
      by_cases h : i.val < j.val
      · simp [h]
      · simp only [h, ite_false]
        unfold sumVerts; rw [listSum_const]; simp
    rw [hdiag, hoff]
  -- Now evaluate decompRHS
  have hrhs1 : listSum (List.finRange k) (fun i => sumVerts (local1D col i)) =
      4 * listSum (List.finRange k) (dirBlue3Path col) +
      2 * listSum (List.finRange k) (dirRedEdge col) -
      2 * listSum (List.finRange k) (dirRed3Path col) := by
    rw [listSum_congr _ _ _ (fun i _ => sumVerts_local1D col i),
        listSum_add, listSum_const_mul, listSum_const_mul, listSum_sub]
    omega
  have hrhs2 : listSum (List.finRange k) (fun i =>
      listSum (List.finRange k) (fun j =>
        if i.val < j.val then sumVerts (localSquare col i j) else 0)) =
      4 * bPairs - 2 * rPairs -
      4 * (((k : Int) - 1) * listSum (List.finRange k) (dirBlueEdge col)) +
      4 * (((k : Int) - 1) * listSum (List.finRange k) (dirRedEdge col)) := by
    have hcongr : listSum (List.finRange k) (fun i =>
        listSum (List.finRange k) (fun j =>
          if i.val < j.val then sumVerts (localSquare col i j) else 0)) =
        listSum (List.finRange k) (fun i =>
          listSum (List.finRange k) (fun j =>
            if i.val < j.val then
              4 * sumVerts (fun v => isBlue col v * (sameDirDeg col v i * sameDirDeg col v j)) -
              2 * sumVerts (fun v => isRed col v * (sameDirDeg col v i * sameDirDeg col v j)) -
              4 * (dirBlueEdge col i + dirBlueEdge col j) +
              4 * (dirRedEdge col i + dirRedEdge col j)
            else 0)) := by
      apply listSum_congr; intro i _
      apply listSum_congr; intro j _
      by_cases h : i.val < j.val
      · simp only [h, ite_true]
        have hij : i ≠ j := fun heq => by subst heq; omega
        exact sumVerts_localSquare col i j hij
      · simp [h]
    rw [hcongr]
    have hsplit4 : ∀ (f1 f2 f3 f4 : Fin k → Fin k → Int),
        listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j =>
          if i.val < j.val then 4 * f1 i j - 2 * f2 i j - 4 * f3 i j + 4 * f4 i j else 0)) =
        4 * listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val < j.val then f1 i j else 0)) -
        2 * listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val < j.val then f2 i j else 0)) -
        4 * listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val < j.val then f3 i j else 0)) +
        4 * listSum (List.finRange k) (fun i => listSum (List.finRange k) (fun j => if i.val < j.val then f4 i j else 0)) := by
      intro f1 f2 f3 f4
      rw [← listSum_const_mul, ← listSum_const_mul, ← listSum_const_mul, ← listSum_const_mul,
          ← listSum_sub, ← listSum_sub, ← listSum_add]
      apply listSum_congr; intro i _
      rw [← listSum_const_mul, ← listSum_const_mul, ← listSum_const_mul, ← listSum_const_mul,
          ← listSum_sub, ← listSum_sub, ← listSum_add]
      apply listSum_congr; intro j _
      by_cases h : i.val < j.val <;> simp [h]
    rw [hsplit4, sum_pairs_add, sum_pairs_add]
  unfold deltaVal decompRHS
  rw [hbSum, hrSum, hbSq, hrSq, hrhs1, hrhs2]
  have hkb : 2 * (k : Int) * (2 * listSum (List.finRange k) (dirBlueEdge col)) =
      4 * ((k : Int) * listSum (List.finRange k) (dirBlueEdge col)) := by
    rw [Int.mul_comm (2 * (k : Int)) (2 * listSum (List.finRange k) (dirBlueEdge col)),
        ← Int.mul_assoc, Int.mul_assoc 2 (listSum (List.finRange k) (dirBlueEdge col)) 2,
        Int.mul_comm (listSum (List.finRange k) (dirBlueEdge col)) 2,
        ← Int.mul_assoc, Int.mul_assoc (2 * 2), Int.mul_comm (listSum (List.finRange k) (dirBlueEdge col)) (k : Int)]
    rfl
  have hkr : 2 * (k : Int) * (2 * listSum (List.finRange k) (dirRedEdge col)) =
      4 * ((k : Int) * listSum (List.finRange k) (dirRedEdge col)) := by
    rw [Int.mul_comm (2 * (k : Int)) (2 * listSum (List.finRange k) (dirRedEdge col)),
        ← Int.mul_assoc, Int.mul_assoc 2 (listSum (List.finRange k) (dirRedEdge col)) 2,
        Int.mul_comm (listSum (List.finRange k) (dirRedEdge col)) 2,
        ← Int.mul_assoc, Int.mul_assoc (2 * 2), Int.mul_comm (listSum (List.finRange k) (dirRedEdge col)) (k : Int)]
    rfl
  have hkm1b : ((k : Int) - 1) * listSum (List.finRange k) (dirBlueEdge col) =
      (k : Int) * listSum (List.finRange k) (dirBlueEdge col) - listSum (List.finRange k) (dirBlueEdge col) := by
    rw [Int.sub_mul, Int.one_mul]
  have hkm1r : ((k : Int) - 1) * listSum (List.finRange k) (dirRedEdge col) =
      (k : Int) * listSum (List.finRange k) (dirRedEdge col) - listSum (List.finRange k) (dirRedEdge col) := by
    rw [Int.sub_mul, Int.one_mul]
  rw [hkb, hkr, hkm1b, hkm1r]
  omega

/-- Nonnegativity of `Δ(col)` for EVERY 2-colouring (even unbalanced) of `T_n^k`. -/
theorem deltaVal_nonneg {k n : Nat} (col : Vert k n → Bool) : 0 ≤ deltaVal col := by
  rw [deltaVal_eq_decompRHS]
  exact decompRHS_nonneg col

/-- **Main Inequality 1 (All Dimensions `k ≥ 1`, All `n`)**:
For every balanced 2-colouring of `T_n^k`, `2 * p_B ≥ p_R` (in exact integer form `2 * bSqSum ≥ rSqSum`). -/
theorem two_bSqSum_ge_rSqSum {k n : Nat} (col : Vert k n → Bool) (hbal : IsBalanced col) :
    rSqSum col ≤ 2 * bSqSum col := by
  have hd := deltaVal_nonneg col
  have heb := edge_balance col hbal
  unfold deltaVal at hd
  rw [heb] at hd
  omega

/-- Colour-swap symmetry: swapping Red and Blue swaps `rSqSum` and `bSqSum`. -/
def swapCol {k n : Nat} (col : Vert k n → Bool) : Vert k n → Bool := fun v => !col v

theorem isBalanced_swap {k n : Nat} (col : Vert k n → Bool) (hbal : IsBalanced col) :
    IsBalanced (swapCol col) := by
  unfold IsBalanced nRed nBlue isRed isBlue swapCol at *
  have h1 : sumVerts (fun v => ind (!(!col v))) = sumVerts (fun v => ind (col v)) :=
    sumVerts_congr _ _ (fun v => by cases col v <;> rfl)
  rw [h1]
  exact hbal.symm

theorem sameDeg_swap {k n : Nat} (col : Vert k n → Bool) (v : Vert k n) :
    sameDeg (swapCol col) v = sameDeg col v := by
  unfold sameDeg sameDirDeg sameNbr swapCol
  apply listSum_congr; intro i _
  cases col v <;> cases col (step v i false) <;> cases col (step v i true) <;> rfl

theorem rSqSum_swap {k n : Nat} (col : Vert k n → Bool) :
    rSqSum (swapCol col) = bSqSum col := by
  unfold rSqSum bSqSum isRed isBlue
  apply sumVerts_congr; intro v
  rw [sameDeg_swap]
  unfold swapCol
  cases col v <;> rfl

theorem bSqSum_swap {k n : Nat} (col : Vert k n → Bool) :
    bSqSum (swapCol col) = rSqSum col := by
  unfold rSqSum bSqSum isRed isBlue
  apply sumVerts_congr; intro v
  rw [sameDeg_swap]
  unfold swapCol
  cases col v <;> rfl

/-- **Main Inequality 1 (Symmetric)**: `2 * p_R ≥ p_B`. -/
theorem two_rSqSum_ge_bSqSum {k n : Nat} (col : Vert k n → Bool) (hbal : IsBalanced col) :
    bSqSum col ≤ 2 * rSqSum col := by
  have h := two_bSqSum_ge_rSqSum (swapCol col) (isBalanced_swap col hbal)
  rw [rSqSum_swap, bSqSum_swap] at h
  exact h

/-- **Main Inequality 2 (All Supporting Hyperplanes for `l ∈ Z`)**:
For every balanced 2-colouring of `T_n^k` and every integer `l`:
`2*k * bSqSum + 2*k * l*(l+1) * nBlue ≥ (2*l + 1) * rSqSum`
(i.e. `p_B - (2l+1)/(2k) * p_R + l(l+1)/(2k)^2 ≥ 0`). -/
theorem hyperplane_ineq {k n : Nat} (col : Vert k n → Bool) (hbal : IsBalanced col) (l : Int)
    (hl : 0 ≤ 2 * l + 1) :
    (2 * l + 1) * rSqSum col ≤
    2 * (k : Int) * bSqSum col + 2 * (k : Int) * (l * (l + 1)) * nBlue col := by
  have hB : 0 ≤ sumVerts (fun v => isBlue col v * ((sameDeg col v - l) * (sameDeg col v - l - 1))) := by
    apply sumVerts_nonneg; intro v
    unfold isBlue ind
    cases col v
    · simp
    · simp only [ite_true, Int.one_mul]
      have hquad : ∀ x : Int, 0 ≤ (x - l) * (x - l - 1) := by
        intro x
        by_cases h : l + 1 ≤ x
        · exact Int.mul_nonneg (by omega) (by omega)
        · have hx : x ≤ l := by omega
          have h1 : x - l ≤ 0 := by omega
          have h2 : x - l - 1 ≤ 0 := by omega
          have h3 : (x - l) * (x - l - 1) = (-(x - l)) * (-(x - l - 1)) := by
            rw [Int.neg_mul_neg]
          rw [h3]
          exact Int.mul_nonneg (by omega) (by omega)
      exact hquad (sameDeg col v)
  have hR : 0 ≤ sumVerts (fun v => isRed col v * (sameDeg col v * (2 * (k : Int) - sameDeg col v))) := by
    apply sumVerts_nonneg; intro v
    unfold isRed ind
    cases col v
    · simp only [Bool.not_false, ite_true, Int.one_mul]
      have ⟨h0, h1⟩ := sameDeg_bounds col v
      exact Int.mul_nonneg h0 (by omega)
    · simp
  have hB_exp : sumVerts (fun v => isBlue col v * ((sameDeg col v - l) * (sameDeg col v - l - 1))) =
      bSqSum col - (2 * l + 1) * bSum col + l * (l + 1) * nBlue col := by
    unfold bSqSum bSum nBlue
    rw [← sumVerts_const_mul, ← sumVerts_const_mul, ← sumVerts_sub, ← sumVerts_add]
    apply sumVerts_congr; intro v
    have halg : ∀ (a b : Int), a * ((b - l) * (b - l - 1)) =
        a * (b * b) - (2 * l + 1) * (a * b) + l * (l + 1) * a := by
      intro a b
      have h1 : (b - l) * (b - l - 1) = b * b - (2 * l + 1) * b + l * (l + 1) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.add_mul,
            Int.mul_one, Int.one_mul]
        have hbl : l * b = b * l := Int.mul_comm l b
        have h2lb : 2 * l * b = 2 * (b * l) := by rw [Int.mul_assoc, hbl]
        omega
      rw [h1, Int.mul_add, Int.mul_sub]
      have h2 : a * ((2 * l + 1) * b) = (2 * l + 1) * (a * b) := by
        rw [← Int.mul_assoc, Int.mul_comm a (2 * l + 1), Int.mul_assoc]
      have h3 : a * (l * (l + 1)) = l * (l + 1) * a := Int.mul_comm _ _
      rw [h2, h3]
    exact halg (isBlue col v) (sameDeg col v)
  have hR_exp : sumVerts (fun v => isRed col v * (sameDeg col v * (2 * (k : Int) - sameDeg col v))) =
      2 * (k : Int) * rSum col - rSqSum col := by
    unfold rSum rSqSum
    rw [← sumVerts_const_mul, ← sumVerts_sub]
    apply sumVerts_congr; intro v
    rw [Int.mul_sub, Int.mul_sub]
    have : isRed col v * (sameDeg col v * (2 * (k : Int))) = 2 * (k : Int) * (isRed col v * sameDeg col v) := by
      rw [Int.mul_comm (sameDeg col v) (2 * (k : Int)), ← Int.mul_assoc,
          Int.mul_comm (isRed col v) (2 * (k : Int)), Int.mul_assoc]
    rw [this]
  rw [hB_exp] at hB
  rw [hR_exp] at hR
  have hcomb : 0 ≤ 2 * (k : Int) * (bSqSum col - (2 * l + 1) * bSum col + l * (l + 1) * nBlue col) +
      (2 * l + 1) * (2 * (k : Int) * rSum col - rSqSum col) :=
    Int.add_nonneg (Int.mul_nonneg (by omega) hB) (Int.mul_nonneg hl hR)
  have heb := edge_balance col hbal
  rw [heb] at hcomb
  have hcancel : 2 * (k : Int) * ((2 * l + 1) * bSum col) = (2 * l + 1) * (2 * (k : Int) * bSum col) := by
    rw [← Int.mul_assoc, Int.mul_comm (2 * (k : Int)) (2 * l + 1), Int.mul_assoc]
  have hdist1 : 2 * (k : Int) * (bSqSum col - (2 * l + 1) * bSum col + l * (l + 1) * nBlue col) =
      2 * (k : Int) * bSqSum col - 2 * (k : Int) * ((2 * l + 1) * bSum col) +
      2 * (k : Int) * (l * (l + 1)) * nBlue col := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_assoc (2 * (k : Int)) (l * (l + 1)) (nBlue col)]
  have hdist2 : (2 * l + 1) * (2 * (k : Int) * bSum col - rSqSum col) =
      (2 * l + 1) * (2 * (k : Int) * bSum col) - (2 * l + 1) * rSqSum col := by
    rw [Int.mul_sub]
  rw [hdist1, hdist2, hcancel] at hcomb
  omega

/-- **Main Inequality 2 (Symmetric)**: swapping Red and Blue. -/
theorem hyperplane_ineq_symm {k n : Nat} (col : Vert k n → Bool) (hbal : IsBalanced col) (l : Int)
    (hl : 0 ≤ 2 * l + 1) :
    (2 * l + 1) * bSqSum col ≤
    2 * (k : Int) * rSqSum col + 2 * (k : Int) * (l * (l + 1)) * nRed col := by
  have h := hyperplane_ineq (swapCol col) (isBalanced_swap col hbal) l hl
  rw [rSqSum_swap, bSqSum_swap] at h
  have hn : nBlue (swapCol col) = nRed col := by
    unfold nBlue nRed isBlue isRed swapCol; rfl
  rw [hn] at h
  exact h

/-! ## Section 3: Exact Membership in the Conjectured Convex Hull `C_k` -/

/-- A vertex `(vx / (2k)^2, vy / (2k)^2)` of the conjectured convex polygon `C_k`:
`{(0,0)} ∪ {(l/(2k), l^2/(2k)^2) : k ≤ l ≤ 2k} ∪ {(l^2/(2k)^2, l/(2k)) : k ≤ l ≤ 2k}`. -/
def IsVertexCk (k : Nat) (vx vy : Int) : Prop :=
  (vx = 0 ∧ vy = 0) ∨
  (∃ l : Nat, k ≤ l ∧ l ≤ 2 * k ∧ vx = 2 * (k : Int) * (l : Int) ∧ vy = (l : Int) * (l : Int)) ∨
  (∃ l : Nat, k ≤ l ∧ l ≤ 2 * k ∧ vx = (l : Int) * (l : Int) ∧ vy = 2 * (k : Int) * (l : Int))

/-- Exact cleared-denominator representation of `(X / (m * (2k)^2), Y / (m * (2k)^2)) ∈ C_k`
as a convex combination of 4 vertices of `C_k` with nonnegative integer weights summing to `W > 0`. -/
def InConvexHullCk (k : Nat) (m X Y : Int) : Prop :=
  ∃ (vx0 vy0 vx1 vy1 vx2 vy2 vx3 vy3 w0 w1 w2 w3 : Int),
    IsVertexCk k vx0 vy0 ∧ IsVertexCk k vx1 vy1 ∧
    IsVertexCk k vx2 vy2 ∧ IsVertexCk k vx3 vy3 ∧
    0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧
    0 < w0 + w1 + w2 + w3 ∧
    (w0 + w1 + w2 + w3) * X = m * (w0 * vx0 + w1 * vx1 + w2 * vx2 + w3 * vx3) ∧
    (w0 + w1 + w2 + w3) * Y = m * (w0 * vy0 + w1 * vy1 + w2 * vy2 + w3 * vy3)

theorem isVertexCk_symm {k : Nat} {vx vy : Int} (h : IsVertexCk k vx vy) :
    IsVertexCk k vy vx := by
  rcases h with ⟨rfl, rfl⟩ | ⟨l, h1, h2, rfl, rfl⟩ | ⟨l, h1, h2, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨l, h1, h2, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨l, h1, h2, rfl, rfl⟩)

theorem inConvexHullCk_symm {k : Nat} {m X Y : Int} (h : InConvexHullCk k m X Y) :
    InConvexHullCk k m Y X := by
  rcases h with ⟨vx0, vy0, vx1, vy1, vx2, vy2, vx3, vy3, w0, w1, w2, w3,
    hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3, hpos, hx, hy⟩
  exact ⟨vy0, vx0, vy1, vx1, vy2, vx2, vy3, vx3, w0, w1, w2, w3,
    isVertexCk_symm hv0, isVertexCk_symm hv1, isVertexCk_symm hv2, isVertexCk_symm hv3,
    hw0, hw1, hw2, hw3, hpos, hy, hx⟩

theorem nRed_add_nBlue {k n : Nat} (col : Vert k n → Bool) :
    nRed col + nBlue col = ((n ^ k : Nat) : Int) := by
  unfold nRed nBlue sumVerts
  rw [← listSum_add]
  have h1 : listSum (allVerts k n) (fun v => isRed col v + isBlue col v) =
      listSum (allVerts k n) (fun _ => 1) := by
    apply listSum_congr; intro v _
    unfold isRed isBlue ind
    cases col v <;> decide
  rw [h1, listSum_const, Int.mul_one, allVerts_length]

theorem nRed_pos_of_balanced {k n : Nat} (hn : 1 ≤ n) (col : Vert k n → Bool)
    (hbal : IsBalanced col) : 0 < nRed col := by
  have htot := nRed_add_nBlue col
  have hpow : 1 ≤ n ^ k := Nat.one_le_pow k n hn
  unfold IsBalanced at hbal
  omega

theorem rSqSum_bounds {k n : Nat} (col : Vert k n → Bool) :
    0 ≤ rSqSum col ∧ rSqSum col ≤ (2 * (k : Int)) * (2 * (k : Int)) * nRed col := by
  constructor
  · unfold rSqSum
    apply sumVerts_nonneg; intro v
    unfold isRed ind
    cases col v
    · simp only [Bool.not_false, ite_true, Int.one_mul]
      have ⟨h0, _⟩ := sameDeg_bounds col v
      exact Int.mul_nonneg h0 h0
    · simp
  · have hdiff : 0 ≤ sumVerts (fun v => isRed col v * ((2 * (k : Int)) * (2 * (k : Int)) - sameDeg col v * sameDeg col v)) := by
      apply sumVerts_nonneg; intro v
      unfold isRed ind
      cases col v
      · simp only [Bool.not_false, ite_true, Int.one_mul]
        have ⟨h0, h1⟩ := sameDeg_bounds col v
        have hsq : sameDeg col v * sameDeg col v ≤ (2 * (k : Int)) * (2 * (k : Int)) :=
          Int.mul_le_mul h1 h1 h0 (by omega)
        omega
      · simp
    have hexp : sumVerts (fun v => isRed col v * ((2 * (k : Int)) * (2 * (k : Int)) - sameDeg col v * sameDeg col v)) =
        (2 * (k : Int)) * (2 * (k : Int)) * nRed col - rSqSum col := by
      unfold nRed rSqSum
      rw [← sumVerts_const_mul, ← sumVerts_sub]
      apply sumVerts_congr; intro v
      rw [Int.mul_sub, Int.mul_comm (isRed col v) ((2 * (k : Int)) * (2 * (k : Int)))]
    rw [hexp] at hdiff
    omega

theorem bSqSum_bounds {k n : Nat} (col : Vert k n → Bool) :
    0 ≤ bSqSum col ∧ bSqSum col ≤ (2 * (k : Int)) * (2 * (k : Int)) * nBlue col := by
  have h := rSqSum_bounds (swapCol col)
  rw [rSqSum_swap] at h
  have hn : nRed (swapCol col) = nBlue col := by
    unfold nRed nBlue isRed isBlue swapCol
    exact sumVerts_congr _ _ (fun v => by cases col v <;> rfl)
  rw [hn] at h
  exact h

/-- Helper: given `X ≥ Y` and the half-space inequalities, construct the exact 4-vertex
convex combination in `C_k`. -/
theorem inConvexHullCk_of_ineqs {k : Nat} (hk : 1 ≤ k) {m X Y : Int}
    (hm : 0 < m)
    (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hXmax : X ≤ (2 * (k : Int)) * (2 * (k : Int)) * m)
    (h2Y : X ≤ 2 * Y)
    (hhyp : ∀ l : Nat, k ≤ l → l < 2 * k →
      (2 * (l : Int) + 1) * X ≤
      2 * (k : Int) * Y + 2 * (k : Int) * ((l : Int) * ((l : Int) + 1)) * m) :
    InConvexHullCk k m X Y := by
  let d : Int := 2 * (k : Int)
  have hd_pos : 0 < d := by omega
  have hv0 : IsVertexCk k 0 0 := Or.inl ⟨rfl, rfl⟩
  have hv1 : IsVertexCk k (d * d) (d * d) := by
    refine Or.inr (Or.inl ⟨2 * k, by omega, Nat.le_refl _, ?_, ?_⟩)
    · dsimp [d]
    · dsimp [d]
  -- Case 1: X ≤ k * d * m (p_R ≤ 1/2)
  by_cases hhalf : X ≤ (k : Int) * d * m
  · have hvk : IsVertexCk k (d * (k : Int)) ((k : Int) * (k : Int)) :=
      Or.inr (Or.inl ⟨k, Nat.le_refl k, by omega, rfl, rfl⟩)
    let w0 : Int := d * d * m - 3 * X + 2 * Y
    let w1 : Int := 2 * Y - X
    let w2 : Int := 4 * (X - Y)
    let w3 : Int := 0
    have hw0 : 0 ≤ w0 := by
      dsimp only [w0, d]
      have hdd : 2 * (k : Int) * (2 * (k : Int)) * m = 2 * ((k : Int) * (2 * (k : Int)) * m) := by
        have h1 : 2 * (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (2 * (k : Int))) := by
          rw [Int.mul_assoc]
        rw [h1, Int.mul_assoc]
      dsimp only [d] at hhalf
      omega
    have hw1 : 0 ≤ w1 := by dsimp [w1]; omega
    have hw2 : 0 ≤ w2 := by dsimp [w2]; omega
    have hw3 : 0 ≤ w3 := by omega
    have hsum : w0 + w1 + w2 + w3 = d * d * m := by dsimp [w0, w1, w2, w3]; omega
    have hpos : 0 < w0 + w1 + w2 + w3 := by
      rw [hsum]
      exact Int.mul_pos (Int.mul_pos hd_pos hd_pos) hm
    have hdd : d * d = 4 * ((k : Int) * (k : Int)) := by
      dsimp [d]
      rw [Int.mul_assoc 2 (k : Int) (2 * (k : Int)),
          Int.mul_comm (k : Int) (2 * (k : Int)),
          Int.mul_assoc 2 (k : Int) (k : Int),
          ← Int.mul_assoc 2 2 ((k : Int) * (k : Int))]
      rfl
    refine ⟨0, 0, d * d, d * d, d * (k : Int), (k : Int) * (k : Int), 0, 0,
      w0, w1, w2, w3, hv0, hv1, hvk, hv0, hw0, hw1, hw2, hw3, hpos, ?_, ?_⟩
    · rw [hsum]
      have hdk : d * (k : Int) = 2 * ((k : Int) * (k : Int)) := by dsimp [d]; rw [Int.mul_assoc]
      have hlin : w0 * 0 + w1 * (d * d) + w2 * (d * (k : Int)) + w3 * 0 = d * d * X := by
        dsimp only [w1, w2, w3]
        rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.add_zero, hdd, hdk]
        have h1 : (2 * Y - X) * (4 * ((k : Int) * (k : Int))) +
            4 * (X - Y) * (2 * ((k : Int) * (k : Int))) =
            ((2 * Y - X) * 4 + 4 * (X - Y) * 2) * ((k : Int) * (k : Int)) := by
          rw [Int.add_mul, ← Int.mul_assoc (2 * Y - X) 4, ← Int.mul_assoc (4 * (X - Y)) 2]
        rw [h1]
        have h2 : (2 * Y - X) * 4 + 4 * (X - Y) * 2 = 4 * X := by omega
        rw [h2, Int.mul_comm (4 * X) ((k : Int) * (k : Int)), ← Int.mul_assoc,
            Int.mul_comm ((k : Int) * (k : Int)) 4, Int.mul_assoc]
      rw [hlin, Int.mul_assoc (d * d) m X, Int.mul_comm m X, ← Int.mul_assoc (d * d) X m, Int.mul_comm (d * d * X) m]
    · rw [hsum]
      have hlin : w0 * 0 + w1 * (d * d) + w2 * ((k : Int) * (k : Int)) + w3 * 0 = d * d * Y := by
        dsimp only [w1, w2, w3]
        rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.add_zero, hdd]
        have h1 : (2 * Y - X) * (4 * ((k : Int) * (k : Int))) +
            4 * (X - Y) * ((k : Int) * (k : Int)) =
            ((2 * Y - X) * 4 + 4 * (X - Y)) * ((k : Int) * (k : Int)) := by
          rw [Int.add_mul, ← Int.mul_assoc (2 * Y - X) 4]
        rw [h1]
        have h2 : (2 * Y - X) * 4 + 4 * (X - Y) = 4 * Y := by omega
        rw [h2, Int.mul_comm (4 * Y) ((k : Int) * (k : Int)), ← Int.mul_assoc,
            Int.mul_comm ((k : Int) * (k : Int)) 4, Int.mul_assoc]
      rw [hlin, Int.mul_assoc (d * d) m Y, Int.mul_comm m Y, ← Int.mul_assoc (d * d) Y m, Int.mul_comm (d * d * Y) m]
  -- Case 2: X > k * d * m
  · by_cases htop : X = d * d * m
    · -- X = d^2 * m; by hyperplane at l = 2k - 1, Y = d^2 * m too!
      have hhyp_top := hhyp (2 * k - 1) (by omega) (by omega)
      have hl_cast : ((2 * k - 1 : Nat) : Int) = d - 1 := by dsimp [d]; omega
      rw [hl_cast, htop] at hhyp_top
      have hY_eq : Y = d * d * m := by
        have h1 : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
        have h3 : 2 * (k : Int) * Y = d * Y := rfl
        rw [h1, h3] at hhyp_top
        have h4 : (2 * d - 1) * (d * d * m) - 2 * (k : Int) * ((d - 1) * (d - 1 + 1)) * m =
            d * (d * d * m) := by
          have ha : d - 1 + 1 = d := by omega
          rw [ha]
          have hb : 2 * (k : Int) * ((d - 1) * d) * m = (d - 1) * (d * d * m) := by
            have h2k : 2 * (k : Int) = d := rfl
            rw [h2k, Int.mul_comm (d - 1) d, ← Int.mul_assoc, Int.mul_comm (d * d) (d - 1),
                Int.mul_assoc (d - 1) (d * d) m]
          rw [hb, ← Int.sub_mul]
          have hc : (2 * d - 1) - (d - 1) = d := by omega
          rw [hc]
        have hdY : d * (d * d * m) ≤ d * Y := by omega
        have hle : d * d * m ≤ Y := by
          by_cases hlt : Y < d * d * m
          · have hsub : 0 ≤ d * (Y - d * d * m) := by rw [Int.mul_sub]; omega
            have hneg : d * (Y - d * d * m) < 0 := Int.mul_neg_of_pos_of_neg hd_pos (by omega)
            omega
          · omega
        omega
      refine ⟨d * d, d * d, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
        hv1, hv0, hv0, hv0, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · simp [htop, Int.mul_comm]
      · simp [hY_eq, Int.mul_comm]
    · -- Strictly below top: k * d * m < X < d * d * m
      have hdm_pos : 0 < d * m := Int.mul_pos hd_pos hm
      have hX_nonneg : 0 ≤ X := by omega
      let q : Int := X / (d * m)
      have hq_lo : (k : Int) ≤ q := by
        have h1 : (k : Int) * (d * m) ≤ X := by rw [← Int.mul_assoc]; omega
        have h2 : ((k : Int) * (d * m)) / (d * m) ≤ X / (d * m) := Int.ediv_le_ediv hdm_pos h1
        rw [Int.mul_ediv_cancel _ (by omega)] at h2
        exact h2
      have hdiv_eq : d * m * q + X % (d * m) = X := Int.mul_ediv_add_emod X (d * m)
      have hq_hi : q < d := by
        by_cases hlt : q < d
        · exact hlt
        · have h1 : d * (d * m) ≤ q * (d * m) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          have h2 : q * (d * m) ≤ X := by
            have hmod : 0 ≤ X % (d * m) := Int.emod_nonneg X (by omega)
            have hcomm : d * m * q = q * (d * m) := Int.mul_comm _ _
            omega
          have h3 : d * (d * m) = d * d * m := (Int.mul_assoc d d m).symm
          have h4 : X ≤ d * d * m := hXmax
          omega
      let l : Nat := q.toNat
      have hl_cast : (l : Int) = q := Int.toNat_of_nonneg (by omega)
      have hl_lo : k ≤ l := by omega
      have hl_hi : l < 2 * k := by dsimp [d] at hq_hi; omega
      have hXl_lo : (l : Int) * d * m ≤ X := by
        rw [hl_cast]
        have hmod : 0 ≤ X % (d * m) := Int.emod_nonneg X (by omega)
        have h1 : q * d * m = d * m * q := by
          rw [Int.mul_assoc, Int.mul_comm q (d * m)]
        omega
      have hXl_hi : X ≤ ((l : Int) + 1) * d * m := by
        rw [hl_cast]
        have hmod : X % (d * m) < d * m := Int.emod_lt_of_pos X hdm_pos
        have h1 : (q + 1) * d * m = d * m * q + d * m := by
          rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_assoc, Int.mul_comm q (d * m)]
        omega
      have hhyp_l := hhyp l hl_lo hl_hi
      have hvl : IsVertexCk k (d * (l : Int)) ((l : Int) * (l : Int)) :=
        Or.inr (Or.inl ⟨l, hl_lo, by omega, rfl, rfl⟩)
      have hvl1 : IsVertexCk k (d * ((l : Int) + 1)) (((l : Int) + 1) * ((l : Int) + 1)) := by
        refine Or.inr (Or.inl ⟨l + 1, by omega, by omega, ?_, ?_⟩)
        · have : ((l + 1 : Nat) : Int) = (l : Int) + 1 := by omega
          rw [this]
        · have : ((l + 1 : Nat) : Int) = (l : Int) + 1 := by omega
          rw [this]
      -- Explicit 4-vertex weights
      let A : Int := d * Y - (2 * (l : Int) + 1) * X + d * ((l : Int) * ((l : Int) + 1)) * m
      have hA_nonneg : 0 ≤ A := by dsimp only [A, d]; omega
      let B : Int := d * X - (2 * (l : Int) + 1) * X + d * ((l : Int) * ((l : Int) + 1)) * m
      have hB_eq : B = ((l : Int) + 1) * (d - (l : Int) - 1) * (X - (l : Int) * d * m) +
          (l : Int) * (d - (l : Int)) * (((l : Int) + 1) * d * m - X) := by
        dsimp only [B]; grind
      have hB_pos : 0 < B := by
        rw [hB_eq]
        have hterm1 : 0 ≤ ((l : Int) + 1) * (d - (l : Int) - 1) * (X - (l : Int) * d * m) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by dsimp [d]; omega)) (by omega)
        have hdl : 0 < (l : Int) * (d - (l : Int)) := Int.mul_pos (by omega) (by dsimp [d]; omega)
        by_cases hlt_hi : X < ((l : Int) + 1) * d * m
        · have hterm2 : 0 < (l : Int) * (d - (l : Int)) * (((l : Int) + 1) * d * m - X) :=
            Int.mul_pos hdl (by omega)
          omega
        · have hXeq : X = ((l : Int) + 1) * d * m := by omega
          have hld : (l : Int) + 1 < d := by
            by_cases hlt : (l : Int) + 1 < d
            · exact hlt
            · have heq : (l : Int) + 1 = d := by dsimp [d]; omega
              rw [heq] at hXeq
              exact False.elim (htop hXeq)
          have hterm1_pos : 0 < ((l : Int) + 1) * (d - (l : Int) - 1) * (X - (l : Int) * d * m) := by
            have hdiff : X - (l : Int) * d * m = d * m := by
              rw [hXeq]; grind
            rw [hdiff]
            exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) hdm_pos
          have hterm2 : 0 ≤ (l : Int) * (d - (l : Int)) * (((l : Int) + 1) * d * m - X) :=
            Int.mul_nonneg (by omega) (by omega)
          omega
      let w0 : Int := (d * d * m - X) * A
      let w1 : Int := X * A
      let w2 : Int := d * d * (((l : Int) + 1) * d * m - X) * (X - Y)
      let w3 : Int := d * d * (X - (l : Int) * d * m) * (X - Y)
      have hXle_ddm : X ≤ d * d * m := hXmax
      have hw0 : 0 ≤ w0 := Int.mul_nonneg (by omega) hA_nonneg
      have hw1 : 0 ≤ w1 := Int.mul_nonneg hX_nonneg hA_nonneg
      have hw2 : 0 ≤ w2 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
      have hw3 : 0 ≤ w3 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
      have hW_eq : w0 + w1 + w2 + w3 = d * d * m * B := by
        dsimp only [w0, w1, w2, w3, A, B]; grind
      have hpos : 0 < w0 + w1 + w2 + w3 := by
        rw [hW_eq]
        exact Int.mul_pos (Int.mul_pos (Int.mul_pos hd_pos hd_pos) hm) hB_pos
      refine ⟨0, 0, d * d, d * d, d * (l : Int), (l : Int) * (l : Int),
        d * ((l : Int) + 1), ((l : Int) + 1) * ((l : Int) + 1),
        w0, w1, w2, w3, hv0, hv1, hvl, hvl1, hw0, hw1, hw2, hw3, hpos, ?_, ?_⟩
      · rw [hW_eq]; dsimp only [w0, w1, w2, w3, A, B]; grind
      · rw [hW_eq]; dsimp only [w0, w1, w2, w3, A, B]; grind

/-- **MAIN THEOREM 1 (Universal Upper Bound for All Dimensions `k ≥ 1` and All `n ≥ 1`)**:
For every dimension `k ≥ 1`, every `n ≥ 1`, and every balanced red-blue colouring `col` of `T_n^k`,
the 2-step stay probability pair `(p_R, p_B)` lies in the conjectured convex hull `C_k`. -/
theorem torus_in_convexHull_Ck {k n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (col : Vert k n → Bool) (hbal : IsBalanced col) :
    InConvexHullCk k (nRed col) (rSqSum col) (bSqSum col) := by
  have hm := nRed_pos_of_balanced hn col hbal
  have ⟨hR0, hRmax⟩ := rSqSum_bounds col
  have ⟨hB0, hBmax⟩ := bSqSum_bounds col
  have hm_eq : nBlue col = nRed col := hbal.symm
  rw [hm_eq] at hBmax
  by_cases hcmp : bSqSum col ≤ rSqSum col
  · refine inConvexHullCk_of_ineqs hk hm hB0 hcmp hRmax (two_bSqSum_ge_rSqSum col hbal) ?_
    intro l hl1 hl2
    have h := hyperplane_ineq col hbal (l : Int) (by omega)
    rw [hm_eq] at h
    exact h
  · apply inConvexHullCk_symm
    refine inConvexHullCk_of_ineqs hk hm hR0 (by omega) hBmax (two_rSqSum_ge_bSqSum col hbal) ?_
    intro l hl1 hl2
    exact hyperplane_ineq_symm col hbal (l : Int) (by omega)

/-! ## Section 4: Complete Resolution for `k = 3` (`P(T^3) = C_3`)

We construct explicit balanced 2-colourings of `T_n^3` asymptotically achieving every
extreme point of `C_3` with explicit `O(1/n)` quantitative error bounds.
Together with `torus_in_convexHull_Ck` (specialized to `k = 3`), this completely
determines the feasible region `P(T^3) = C_3`.
-/

/-- Unfold a 3D torus vertex sum into a triple sum over `x, y, z : Fin n`. -/
def mkVert3 {n : Nat} (x y z : Fin n) : Vert 3 n :=
  vcons x (vcons y (vcons z (fun i => Fin.elim0 i)))

theorem mkVert3_0 {n : Nat} (x y z : Fin n) : mkVert3 x y z ⟨0, by omega⟩ = x := rfl
theorem mkVert3_1 {n : Nat} (x y z : Fin n) : mkVert3 x y z ⟨1, by omega⟩ = y := rfl
theorem mkVert3_2 {n : Nat} (x y z : Fin n) : mkVert3 x y z ⟨2, by omega⟩ = z := rfl

theorem sumVerts_3 {n : Nat} (f : Vert 3 n → Int) :
    sumVerts f =
    listSum (List.finRange n) (fun x =>
      listSum (List.finRange n) (fun y =>
        listSum (List.finRange n) (fun z => f (mkVert3 x y z)))) := by
  unfold sumVerts mkVert3
  change listSum ((List.finRange n).flatMap fun x =>
    ((List.finRange n).flatMap fun y =>
      ((List.finRange n).flatMap fun z =>
        ([fun i => Fin.elim0 i]).map (vcons z)).map (vcons y)).map (vcons x)) f = _
  simp only [listSum_flatMap, listSum_map, listSum_cons, listSum_nil, Int.add_zero]

theorem map_val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.range_succ_eq_map]
    congr 1
    have hcomp : (Fin.val ∘ Fin.succ : Fin n → Nat) = (Nat.succ ∘ Fin.val) := rfl
    rw [hcomp, ← List.map_map, ih]

/-- Counting elements `z ∈ Fin n` with `(offset + c * z) % q ≠ 0` when `q ∣ n` and
`z ↦ (offset + c * z) % q` hits `0` exactly once per block of length `q`. -/
theorem count_mod_block {q m : Nat} (g : Nat → Bool)
    (hper : ∀ t : Nat, g (t + q) = g t)
    (hblock : listSum (List.finRange q) (fun r => ind (g r.val)) = ((q - 1 : Nat) : Int)) :
    listSum (List.finRange (m * q)) (fun z => ind (g z.val)) = (m : Int) * ((q - 1 : Nat) : Int) := by
  have hshift : ∀ (k t : Nat), g (k * q + t) = g t := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k' ih' =>
      intro t
      have h1 : (k' + 1) * q + t = (k' * q + t) + q := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [h1, hper, ih']
  have haux : ∀ k : Nat,
      listSum (List.range (k * q)) (fun t => ind (g t)) = (k : Int) * ((q - 1 : Nat) : Int) := by
    intro k
    induction k with
    | zero => simp [listSum_nil]
    | succ k ih =>
      have hmul : (k + 1) * q = k * q + q := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, List.range_add, listSum_append, ih, listSum_map]
      have hcong : listSum (List.range q) (fun t => ind (g (k * q + t))) =
          listSum (List.range q) (fun t => ind (g t)) :=
        listSum_congr _ _ _ (fun t _ => by rw [hshift])
      have hfin : listSum (List.range q) (fun t => ind (g t)) =
          listSum (List.finRange q) (fun r => ind (g r.val)) := by
        rw [← map_val_finRange q, listSum_map]
      rw [hcong, hfin, hblock]
      have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
  have hconv : listSum (List.finRange (m * q)) (fun z => ind (g z.val)) =
      listSum (List.range (m * q)) (fun t => ind (g t)) := by
    rw [← map_val_finRange (m * q), listSum_map]
  rw [hconv]
  exact haux m

/-- Count `x ∈ Fin n` with `x.val < a` (for `a ≤ n`). -/
theorem count_lt_finRange {n a : Nat} (ha : a ≤ n) :
    listSum (List.finRange n) (fun x => ind (decide (x.val < a))) = (a : Int) := by
  have haux : ∀ k : Nat, k ≤ n →
      listSum (List.range k) (fun t => ind (decide (t < a))) = (if k ≤ a then (k : Int) else (a : Int)) := by
    intro k
    induction k with
    | zero => intro _; simp [listSum_nil]
    | succ k ih =>
      intro hk
      rw [List.range_succ, listSum_append, listSum_cons, listSum_nil, ih (by omega)]
      by_cases hka : k < a
      · have h1 : decide (k < a) = true := decide_eq_true hka
        rw [h1]; unfold ind; simp only [ite_true]
        have hle1 : k ≤ a := by omega
        have hle2 : k + 1 ≤ a := by omega
        simp [hle1, hle2]
      · have h1 : decide (k < a) = false := decide_eq_false hka
        rw [h1]; unfold ind; simp only [Bool.false_eq_true, ite_false]
        by_cases hkeq : k = a
        · subst hkeq
          have hle1 : k ≤ k := Nat.le_refl k
          have hle2 : ¬(k + 1 ≤ k) := by omega
          simp only [hle1, hle2, ite_true, ite_false]; omega
        · have hle1 : ¬(k ≤ a) := by omega
          have hle2 : ¬(k + 1 ≤ a) := by omega
          simp only [hle1, hle2, ite_false]; omega
  have hconv : listSum (List.finRange n) (fun x => ind (decide (x.val < a))) =
      listSum (List.range n) (fun t => ind (decide (t < a))) := by
    rw [← map_val_finRange n, listSum_map]
  rw [hconv, haux n (Nat.le_refl n)]
  by_cases hle : n ≤ a
  · simp [hle]; omega
  · simp [hle]

/-- **Extreme Point `(0, 0)`**: Chessboard colouring of `T_{2m}^3` achieves `(p_R, p_B) = (0, 0)` exactly. -/
def chessCol (m : Nat) (v : Vert 3 (2 * m)) : Bool :=
  ((v ⟨0, by omega⟩).val + (v ⟨1, by omega⟩).val + (v ⟨2, by omega⟩).val) % 2 == 1

theorem chessCol_balanced (m : Nat) : IsBalanced (chessCol m) := by
  have hb : nBlue (chessCol m) = (2 * m : Int) * (2 * m : Int) * (m : Int) := by
    unfold nBlue
    rw [sumVerts_3]
    have hinner : ∀ x y : Fin (2 * m),
        listSum (List.finRange (2 * m)) (fun z => isBlue (chessCol m) (mkVert3 x y z)) = (m : Int) := by
      intro x y
      have heq : ∀ z : Fin (2 * m),
          isBlue (chessCol m) (mkVert3 x y z) = ind ((x.val + y.val + z.val) % 2 == 1) := by
        intro z; rfl
      rw [listSum_congr _ _ _ (fun z _ => heq z)]
      have hcnt := count_mod_block (q := 2) (m := m)
        (g := fun t => (x.val + y.val + t) % 2 == 1)
        (fun t => by
          have : (x.val + y.val + (t + 2)) % 2 = (x.val + y.val + t) % 2 := by omega
          rw [this])
        (by
          have hfr : List.finRange 2 = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
          rw [hfr, listSum_cons, listSum_cons, listSum_nil]
          have : (x.val + y.val) % 2 = 0 ∨ (x.val + y.val) % 2 = 1 := by omega
          rcases this with h0 | h1
          · have e1 : (x.val + y.val + 1) % 2 = 1 := by omega
            simp [h0, e1, ind]
          · have e1 : (x.val + y.val + 1) % 2 = 0 := by omega
            simp [h1, e1, ind])
      have hconv1 : listSum (List.finRange (2 * m)) (fun z => ind ((x.val + y.val + z.val) % 2 == 1)) =
          listSum (List.range (2 * m)) (fun t => ind ((x.val + y.val + t) % 2 == 1)) := by
        rw [← map_val_finRange (2 * m), listSum_map]
      have hconv2 : listSum (List.finRange (m * 2)) (fun z => ind ((x.val + y.val + z.val) % 2 == 1)) =
          listSum (List.range (m * 2)) (fun t => ind ((x.val + y.val + t) % 2 == 1)) := by
        rw [← map_val_finRange (m * 2), listSum_map]
      have hlist : List.range (2 * m) = List.range (m * 2) := congrArg List.range (Nat.mul_comm 2 m)
      rw [hconv1, hlist, ← hconv2, hcnt]
      have h1 : ((2 - 1 : Nat) : Int) = 1 := rfl
      rw [h1, Int.mul_one]
    have hy : ∀ x : Fin (2 * m),
        listSum (List.finRange (2 * m)) (fun y => listSum (List.finRange (2 * m)) (fun z => isBlue (chessCol m) (mkVert3 x y z))) =
        (2 * m : Int) * (m : Int) := by
      intro x
      rw [listSum_congr _ _ _ (fun y _ => hinner x y), listSum_const, List.length_finRange]
      rfl
    rw [listSum_congr _ _ _ (fun x _ => hy x), listSum_const, List.length_finRange]
    have hcast : ((2 * m : Nat) : Int) = 2 * (m : Int) := by omega
    rw [hcast]
    grind
  have htot := nRed_add_nBlue (chessCol m)
  unfold IsBalanced
  have hpow : (((2 * m) ^ 3 : Nat) : Int) = 2 * ((2 * m : Int) * (2 * m : Int) * (m : Int)) := by
    have : (2 * m) ^ 3 = 2 * (2 * m * (2 * m) * m) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; grind
    rw [this]; grind
  omega

theorem chessCol_zero_probs (m : Nat) (hm : 1 ≤ m) :
    rSqSum (chessCol m) = 0 ∧ bSqSum (chessCol m) = 0 := by
  have hdeg0 : ∀ v : Vert 3 (2 * m), sameDeg (chessCol m) v = 0 := by
    intro v
    have hnbr0 : ∀ (i : Fin 3) (pos : Bool), sameNbr (chessCol m) v i pos = 0 := by
      intro i pos
      have hpar : ∀ (a : Fin (2 * m)) (b : Bool), (shiftCoord a b).val % 2 ≠ a.val % 2 := by
        intro a b
        have hlt := a.isLt
        cases b
        · change ((a.val + (2 * m - 1)) % (2 * m)) % 2 ≠ a.val % 2
          by_cases h0 : a.val = 0
          · rw [h0]
            have hlt1 : 0 + (2 * m - 1) < 2 * m := by omega
            rw [Nat.mod_eq_of_lt hlt1]; omega
          · have h1 : a.val + (2 * m - 1) = (a.val - 1) + 2 * m := by omega
            have h2 : a.val - 1 < 2 * m := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
            omega
        · change ((a.val + 1) % (2 * m)) % 2 ≠ a.val % 2
          by_cases h1 : a.val + 1 < 2 * m
          · rw [Nat.mod_eq_of_lt h1]; omega
          · have heq : a.val + 1 = 2 * m := by omega
            rw [heq, Nat.mod_self]; omega
      have hne : chessCol m (step v i pos) ≠ chessCol m v := by
        unfold chessCol step
        have hcases : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
          rcases i with ⟨iv, hv⟩
          have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hmod_ne : ∀ (a b : Nat), a % 2 ≠ b % 2 → ((a % 2 == 1) ≠ (b % 2 == 1)) := by
          intro a b hab heq
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all
        rcases hcases with hi0 | hi1 | hi2
        · rw [hi0]
          have hp := hpar (v ⟨0, by omega⟩) pos
          simp only [ite_true]
          have hne1 : (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := by intro h; cases h
          have hne2 : (⟨2, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := by intro h; cases h
          simp only [hne1, hne2, ite_false]
          exact hmod_ne _ _ (by omega)
        · rw [hi1]
          have hp := hpar (v ⟨1, by omega⟩) pos
          simp only [ite_true]
          have hne0 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ := by intro h; cases h
          have hne2 : (⟨2, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ := by intro h; cases h
          simp only [hne0, hne2, ite_false]
          exact hmod_ne _ _ (by omega)
        · rw [hi2]
          have hp := hpar (v ⟨2, by omega⟩) pos
          simp only [ite_true]
          have hne0 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := by intro h; cases h
          have hne1 : (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := by intro h; cases h
          simp only [hne0, hne1, ite_false]
          exact hmod_ne _ _ (by omega)
      unfold sameNbr ind
      cases h1 : chessCol m (step v i pos) <;> cases h2 : chessCol m v <;> simp_all
    unfold sameDeg sameDirDeg
    have hz : listSum (List.finRange 3) (fun i => sameNbr (chessCol m) v i false + sameNbr (chessCol m) v i true) =
        listSum (List.finRange 3) (fun _ => 0) :=
      listSum_congr _ _ _ (fun i _ => by rw [hnbr0 i false, hnbr0 i true]; rfl)
    rw [hz, listSum_const]; simp
  constructor
  · unfold rSqSum
    have hz : sumVerts (fun v => isRed (chessCol m) v * (sameDeg (chessCol m) v * sameDeg (chessCol m) v)) =
        sumVerts (fun _ => 0) :=
      sumVerts_congr _ _ (fun v => by rw [hdeg0 v]; simp)
    rw [hz]; unfold sumVerts; rw [listSum_const]; simp
  · unfold bSqSum
    have hz : sumVerts (fun v => isBlue (chessCol m) v * (sameDeg (chessCol m) v * sameDeg (chessCol m) v)) =
        sumVerts (fun _ => 0) :=
      sumVerts_congr _ _ (fun v => by rw [hdeg0 v]; simp)
    rw [hz]; unfold sumVerts; rw [listSum_const]; simp

/-! ### General Slab + Linear Independent Exact `r`-Cover Construction on `T_n^3` -/

/-- The slab-cover colouring on `T_n^3`:
Blue iff `x < a` AND `(c0*x + c1*y + c2*z) % q ≠ 0`. -/
def slabCoverCol (n a q c0 c1 c2 : Nat) (v : Vert 3 n) : Bool :=
  decide ((v ⟨0, by omega⟩).val < a) &&
  ((c0 * (v ⟨0, by omega⟩).val + c1 * (v ⟨1, by omega⟩).val + c2 * (v ⟨2, by omega⟩).val) % q != 0)

/-- General quantitative error bound for `slabCoverCol` on `T_n^3`:
Given an independent exact `r`-cover mod `q` (where `l = 6 - r`), with `q ∣ n` and
exact balance `2 * a * (q - 1) = q * n`, we prove:
1. `IsBalanced col`, and
2. `|rSqSum - 6 * l * nRed| ≤ 144 * n^2` (i.e. `|p_R - l/6| ≤ 8 / n`), and
3. `|bSqSum - l^2 * nBlue| ≤ 144 * n^2` (i.e. `|p_B - l^2/36| ≤ 8 / n`). -/
private theorem poly_ideal_red (q1 q n a r nr : Int)
    (h2r : 2 * nr = n * n * n)
    (hbal : 2 * a * q1 = q * n)
    (hrq : r * q1 = 6)
    (hq1 : q1 = q - 1) :
    2 * q1 * (36 * n * n * (n - a)) = 2 * q1 * (6 * (6 - r) * nr) := by
  grind

theorem slabCover_main {n a q c0 c1 c2 r m : Nat}
    (hq : 2 ≤ q) (hn_eq : n = m * q) (hm : 1 ≤ m)
    (ha_lo : 2 ≤ a) (ha_hi : a + 2 ≤ n)
    (hr_le : r ≤ 6) (hr_q : r * (q - 1) = 6)
    (hbal_eq : 2 * a * (q - 1) = q * n)
    (hblock : ∀ off : Nat,
      listSum (List.finRange q) (fun z => ind ((off + c2 * z.val) % q != 0)) = ((q - 1 : Nat) : Int))
    (hcover_red :
      (c0 % q != 0) = true ∧ ((q - c0 % q) % q != 0) = true ∧
      (c1 % q != 0) = true ∧ ((q - c1 % q) % q != 0) = true ∧
      (c2 % q != 0) = true ∧ ((q - c2 % q) % q != 0) = true)
    (hcover_blue : ∀ rem : Nat, rem < q → rem ≠ 0 →
      ind ((rem + c0) % q != 0) + ind ((rem + (q - c0 % q)) % q != 0) +
      ind ((rem + c1) % q != 0) + ind ((rem + (q - c1 % q)) % q != 0) +
      ind ((rem + c2) % q != 0) + ind ((rem + (q - c2 % q)) % q != 0) = (6 - (r : Int))) :
    let col := slabCoverCol n a q c0 c1 c2
    let l : Int := 6 - (r : Int)
    IsBalanced col ∧
    (6 * l * nRed col - 144 * (n : Int) * (n : Int) ≤ rSqSum col ∧
     rSqSum col ≤ 6 * l * nRed col + 144 * (n : Int) * (n : Int)) ∧
    (l * l * nBlue col - 144 * (n : Int) * (n : Int) ≤ bSqSum col ∧
     bSqSum col ≤ l * l * nBlue col + 144 * (n : Int) * (n : Int)) := by
  intro col l
  have hq_pos : 0 < q := by omega
  have hn_pos : 0 < n := by
    have : 1 ≤ m * q := Nat.mul_pos hm hq_pos
    omega
  -- Step 1: Exact count of Blue vertices per (x, y) slice
  have hblue_slice : ∀ x y : Fin n,
      listSum (List.finRange n) (fun z => isBlue col (mkVert3 x y z)) =
      if x.val < a then (m : Int) * ((q - 1 : Nat) : Int) else 0 := by
    intro x y
    by_cases hx : x.val < a
    · simp only [hx, ite_true]
      have hconv : ∀ z : Fin n,
          isBlue col (mkVert3 x y z) = ind (((c0 * x.val + c1 * y.val) + c2 * z.val) % q != 0) := by
        intro z
        unfold isBlue col slabCoverCol mkVert3
        have hxdec : decide (x.val < a) = true := decide_eq_true hx
        simp [vcons, hxdec]
      rw [listSum_congr _ _ _ (fun z _ => hconv z)]
      have hcnt := count_mod_block (q := q) (m := m)
        (g := fun t => ((c0 * x.val + c1 * y.val) + c2 * t) % q != 0)
        (fun t => by
          have h1 : (c0 * x.val + c1 * y.val) + c2 * (t + q) =
                    ((c0 * x.val + c1 * y.val) + c2 * t) + c2 * q := by
            rw [Nat.mul_add]; omega
          rw [h1, Nat.add_mul_mod_self_right])
        (hblock (c0 * x.val + c1 * y.val))
      subst hn_eq
      exact hcnt
    · simp only [hx, ite_false]
      have hconv : ∀ z : Fin n, isBlue col (mkVert3 x y z) = 0 := by
        intro z
        unfold isBlue col slabCoverCol mkVert3
        have hxdec : decide (x.val < a) = false := decide_eq_false hx
        simp [vcons, hxdec, ind]
      rw [listSum_congr _ _ _ (fun z _ => hconv z), listSum_const]; simp
  have hnBlue_eq : nBlue col = (a : Int) * (n : Int) * ((m : Int) * ((q - 1 : Nat) : Int)) := by
    unfold nBlue
    rw [sumVerts_3]
    have hy : ∀ x : Fin n,
        listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z => isBlue col (mkVert3 x y z))) =
        ind (decide (x.val < a)) * ((n : Int) * ((m : Int) * ((q - 1 : Nat) : Int))) := by
      intro x
      rw [listSum_congr _ _ _ (fun y _ => hblue_slice x y), listSum_const, List.length_finRange]
      by_cases hx : x.val < a
      · simp [hx, ind]
      · simp [hx, ind]
    rw [listSum_congr _ _ _ (fun x _ => hy x)]
    have hpull : listSum (List.finRange n) (fun x => ind (decide (x.val < a)) * ((n : Int) * ((m : Int) * ((q - 1 : Nat) : Int)))) =
        ((n : Int) * ((m : Int) * ((q - 1 : Nat) : Int))) * listSum (List.finRange n) (fun x => ind (decide (x.val < a))) := by
      rw [← listSum_const_mul]
      exact listSum_congr _ _ _ (fun x _ => Int.mul_comm _ _)
    rw [hpull, count_lt_finRange (by omega)]
    grind
  have h2b : 2 * nBlue col = ((n ^ 3 : Nat) : Int) := by
    rw [hnBlue_eq]
    have hnat : 2 * a * n * (m * (q - 1)) = n ^ 3 := by
      have h3 : n ^ 3 = n * n * n := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      rw [h3]
      grind
    grind
  have hbal : IsBalanced col := by
    have htot := nRed_add_nBlue col
    unfold IsBalanced
    omega
  -- Step 2: Modular arithmetic for coordinate shifts (since q ∣ n)
  have hmod_step_true : ∀ (w : Fin n) (c rest : Nat),
      (rest + c * (shiftCoord w true).val) % q = ((rest + c * w.val) % q + c) % q := by
    intro w c rest
    have hlt := w.isLt
    change (rest + c * ((w.val + 1) % n)) % q = ((rest + c * w.val) % q + c) % q
    have hsh : ((w.val + 1) % n) % q = (w.val + 1) % q := by
      by_cases h1 : w.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1]
      · have heq : w.val + 1 = n := by omega
        rw [heq, Nat.mod_self, Nat.zero_mod, hn_eq, Nat.mul_mod_left]
    rw [Nat.add_mod, Nat.mul_mod, hsh, ← Nat.mul_mod, ← Nat.add_mod]
    have h2 : rest + c * (w.val + 1) = (rest + c * w.val) + c := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h2, Nat.add_mod, Nat.add_mod ((rest + c * w.val) % q) c q, Nat.mod_mod]
  have hmod_step_false : ∀ (w : Fin n) (c rest : Nat),
      (rest + c * (shiftCoord w false).val) % q = ((rest + c * w.val) % q + (q - c % q)) % q := by
    intro w c rest
    have hlt := w.isLt
    change (rest + c * ((w.val + (n - 1)) % n)) % q = ((rest + c * w.val) % q + (q - c % q)) % q
    have hsh : ((w.val + (n - 1)) % n) % q = (w.val + (q - 1)) % q := by
      by_cases h0 : w.val = 0
      · rw [h0]
        have h1lt : n - 1 < n := by omega
        rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt h1lt]
        have h2 : n - 1 = (q - 1) + (m - 1) * q := by
          have hm1 : m = (m - 1) + 1 := by omega
          have hmq : m * q = (m - 1) * q + q := by
            calc m * q = ((m - 1) + 1) * q := by rw [← hm1]
              _ = (m - 1) * q + 1 * q := Nat.add_mul (m - 1) 1 q
              _ = (m - 1) * q + q := by rw [Nat.one_mul]
          omega
        rw [h2, Nat.add_mul_mod_self_right]
      · have h1 : w.val + (n - 1) = (w.val - 1) + n := by omega
        have h1lt : w.val - 1 < n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]
        have h2 : w.val + (q - 1) = (w.val - 1) + q := by omega
        rw [h2, Nat.add_mod_right]
    rw [Nat.add_mod, Nat.mul_mod, hsh, ← Nat.mul_mod, ← Nat.add_mod]
    have hcq : (c * (q - 1)) % q = (q - c % q) % q := by
      have h1 : c = (c / q) * q + c % q := by
        have := Nat.div_add_mod c q; rw [Nat.mul_comm] at this; omega
      have h2 : c * (q - 1) + c = c * q := by
        have : (q - 1) + 1 = q := by omega
        calc c * (q - 1) + c = c * (q - 1) + c * 1 := by rw [Nat.mul_one]
          _ = c * ((q - 1) + 1) := by rw [← Nat.mul_add]
          _ = c * q := by rw [this]
      have h3 : c * (q - 1) + c % q + (c / q) * q = c * q := by omega
      have h4 : (c * (q - 1) + c % q) % q = 0 := by
        have hmod := congrArg (· % q) h3
        rw [Nat.add_mul_mod_self_right, Nat.mul_mod_left] at hmod
        exact hmod
      have hcm : c % q < q := Nat.mod_lt c hq_pos
      have h5 : (c * (q - 1)) % q < q := Nat.mod_lt _ hq_pos
      rw [Nat.add_mod] at h4
      by_cases hcz : c % q = 0
      · rw [hcz, Nat.sub_zero, Nat.mod_self]
        rw [hcz, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at h4
        exact h4
      · have hmod_sub : (q - c % q) % q = q - c % q := Nat.mod_eq_of_lt (by omega)
        rw [hmod_sub]
        have h6 : ((c * (q - 1)) % q + c % q) % q = 0 := by
          have hcm2 : c % q % q = c % q := Nat.mod_eq_of_lt hcm
          rw [hcm2] at h4; exact h4
        have hlt_sum : (c * (q - 1)) % q + c % q < 2 * q := by omega
        by_cases hgt : q ≤ (c * (q - 1)) % q + c % q
        · have hsub2 : (c * (q - 1)) % q + c % q = ((c * (q - 1)) % q + c % q - q) + q := by omega
          rw [hsub2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h6
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h6
          omega
    have h3 : (rest + c * (w.val + (q - 1))) % q = ((rest + c * w.val) + c * (q - 1)) % q := by
      rw [Nat.mul_add]; congr 1; omega
    rw [h3, Nat.add_mod, hcq, ← Nat.add_mod, Nat.add_mod, Nat.add_mod ((rest + c * w.val) % q) (q - c % q) q, Nat.mod_mod]
  -- Step 3: Exact interior sameDeg for x ∈ (0, a - 1) and x ∈ (a, n - 1)
  have hdeg_in_slab : ∀ (x y z : Fin n), 0 < x.val → x.val + 1 < a →
      let v := mkVert3 x y z
      sameDeg col v = if col v then l else 0 := by
    intro x y z hx0 hxa v
    have hfr3 : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := rfl
    have hx_lt : x.val < a := by omega
    have hx_m_lt : (shiftCoord x false).val < a := by
      change (x.val + (n - 1)) % n < a
      have h1 : x.val + (n - 1) = (x.val - 1) + n := by omega
      have hlt1 : x.val - 1 < n := by have := x.isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]; omega
    have hx_p_lt : (shiftCoord x true).val < a := by
      change (x.val + 1) % n < a
      have hlt1 : x.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt1]; omega
    let S := c0 * x.val + c1 * y.val + c2 * z.val
    let rem := S % q
    have hrem_lt : rem < q := Nat.mod_lt S hq_pos
    have hcv : col v = (rem != 0) := by
      unfold col slabCoverCol v mkVert3
      simp [vcons, decide_eq_true hx_lt, rem, S]
    have hc0m : col (step v ⟨0, by omega⟩ false) = ((rem + (q - c0 % q)) % q != 0) := by
      have hst : step v ⟨0, by omega⟩ false = mkVert3 (shiftCoord x false) y z := step_vcons_zero _ _ _
      rw [hst]
      change (decide ((shiftCoord x false).val < a) && ((c0 * (shiftCoord x false).val + c1 * y.val + c2 * z.val) % q != 0)) = _
      rw [decide_eq_true hx_m_lt, Bool.true_and]
      have hrew : c0 * (shiftCoord x false).val + c1 * y.val + c2 * z.val =
          (c1 * y.val + c2 * z.val) + c0 * (shiftCoord x false).val := by omega
      have hrew2 : (c1 * y.val + c2 * z.val) + c0 * x.val = S := by dsimp [S]; omega
      rw [hrew, hmod_step_false, hrew2]
    have hc0p : col (step v ⟨0, by omega⟩ true) = ((rem + c0) % q != 0) := by
      have hst : step v ⟨0, by omega⟩ true = mkVert3 (shiftCoord x true) y z := step_vcons_zero _ _ _
      rw [hst]
      change (decide ((shiftCoord x true).val < a) && ((c0 * (shiftCoord x true).val + c1 * y.val + c2 * z.val) % q != 0)) = _
      rw [decide_eq_true hx_p_lt, Bool.true_and]
      have hrew : c0 * (shiftCoord x true).val + c1 * y.val + c2 * z.val =
          (c1 * y.val + c2 * z.val) + c0 * (shiftCoord x true).val := by omega
      have hrew2 : (c1 * y.val + c2 * z.val) + c0 * x.val = S := by dsimp [S]; omega
      rw [hrew, hmod_step_true, hrew2]
    have hc1m : col (step v ⟨1, by omega⟩ false) = ((rem + (q - c1 % q)) % q != 0) := by
      have hst : step v ⟨1, by omega⟩ false = mkVert3 x (shiftCoord y false) z := by
        unfold v mkVert3; rw [step_vcons_succ (i := ⟨0, by omega⟩), step_vcons_zero]
      rw [hst]
      change (decide (x.val < a) && ((c0 * x.val + c1 * (shiftCoord y false).val + c2 * z.val) % q != 0)) = _
      rw [decide_eq_true hx_lt, Bool.true_and]
      have hrew : c0 * x.val + c1 * (shiftCoord y false).val + c2 * z.val =
          (c0 * x.val + c2 * z.val) + c1 * (shiftCoord y false).val := by omega
      have hrew2 : (c0 * x.val + c2 * z.val) + c1 * y.val = S := by dsimp [S]; omega
      rw [hrew, hmod_step_false, hrew2]
    have hc1p : col (step v ⟨1, by omega⟩ true) = ((rem + c1) % q != 0) := by
      have hst : step v ⟨1, by omega⟩ true = mkVert3 x (shiftCoord y true) z := by
        unfold v mkVert3; rw [step_vcons_succ (i := ⟨0, by omega⟩), step_vcons_zero]
      rw [hst]
      change (decide (x.val < a) && ((c0 * x.val + c1 * (shiftCoord y true).val + c2 * z.val) % q != 0)) = _
      rw [decide_eq_true hx_lt, Bool.true_and]
      have hrew : c0 * x.val + c1 * (shiftCoord y true).val + c2 * z.val =
          (c0 * x.val + c2 * z.val) + c1 * (shiftCoord y true).val := by omega
      have hrew2 : (c0 * x.val + c2 * z.val) + c1 * y.val = S := by dsimp [S]; omega
      rw [hrew, hmod_step_true, hrew2]
    have hc2m : col (step v ⟨2, by omega⟩ false) = ((rem + (q - c2 % q)) % q != 0) := by
      have hst : step v ⟨2, by omega⟩ false = mkVert3 x y (shiftCoord z false) := by
        unfold v mkVert3; rw [step_vcons_succ (i := ⟨1, by omega⟩), step_vcons_succ (i := ⟨0, by omega⟩), step_vcons_zero]
      rw [hst]
      change (decide (x.val < a) && ((c0 * x.val + c1 * y.val + c2 * (shiftCoord z false).val) % q != 0)) = _
      rw [decide_eq_true hx_lt, Bool.true_and]
      have hrew2 : (c0 * x.val + c1 * y.val) + c2 * z.val = S := rfl
      rw [hmod_step_false, hrew2]
    have hc2p : col (step v ⟨2, by omega⟩ true) = ((rem + c2) % q != 0) := by
      have hst : step v ⟨2, by omega⟩ true = mkVert3 x y (shiftCoord z true) := by
        unfold v mkVert3; rw [step_vcons_succ (i := ⟨1, by omega⟩), step_vcons_succ (i := ⟨0, by omega⟩), step_vcons_zero]
      rw [hst]
      change (decide (x.val < a) && ((c0 * x.val + c1 * y.val + c2 * (shiftCoord z true).val) % q != 0)) = _
      rw [decide_eq_true hx_lt, Bool.true_and]
      have hrew2 : (c0 * x.val + c1 * y.val) + c2 * z.val = S := rfl
      rw [hmod_step_true, hrew2]
    unfold sameDeg sameDirDeg sameNbr
    rw [hfr3, listSum_cons, listSum_cons, listSum_cons, listSum_nil, Int.add_zero]
    rw [hcv, hc0m, hc0p, hc1m, hc1p, hc2m, hc2p]
    by_cases hrz : rem = 0
    · rw [hrz]
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.zero_add]
      rcases hcover_red with ⟨h1, h2, h3, h4, h5, h6⟩
      simp [h1, h2, h3, h4, h5, h6, ind]
    · have hne : (rem != 0) = true := bne_iff_ne.mpr hrz
      rw [hne]
      simp only [ite_true, beq_true]
      have hb := hcover_blue rem hrem_lt hrz
      dsimp only [l]
      omega
  have hdeg_out_slab : ∀ (x y z : Fin n), a < x.val → x.val + 1 < n →
      let v := mkVert3 x y z
      col v = false ∧ sameDeg col v = 6 := by
    intro x y z hxa hxn v
    have hfr3 : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := rfl
    have hx_ge : ¬(x.val < a) := by omega
    have hx_m_ge : ¬((shiftCoord x false).val < a) := by
      change ¬((x.val + (n - 1)) % n < a)
      have : x.val + (n - 1) = (x.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hx_p_ge : ¬((shiftCoord x true).val < a) := by
      change ¬((x.val + 1) % n < a)
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hcv : col v = false := by
      unfold col slabCoverCol v mkVert3; simp [vcons, decide_eq_false hx_ge]
    have hc0m : col (step v ⟨0, by omega⟩ false) = false := by
      unfold col slabCoverCol v mkVert3; rw [step_vcons_zero]; simp [vcons, decide_eq_false hx_m_ge]
    have hc0p : col (step v ⟨0, by omega⟩ true) = false := by
      unfold col slabCoverCol v mkVert3; rw [step_vcons_zero]; simp [vcons, decide_eq_false hx_p_ge]
    have hc1m : col (step v ⟨1, by omega⟩ false) = false := by
      unfold col slabCoverCol v mkVert3
      rw [step_vcons_succ (i := ⟨0, by omega⟩), step_vcons_zero]; simp [vcons, decide_eq_false hx_ge]
    have hc1p : col (step v ⟨1, by omega⟩ true) = false := by
      unfold col slabCoverCol v mkVert3
      rw [step_vcons_succ (i := ⟨0, by omega⟩), step_vcons_zero]; simp [vcons, decide_eq_false hx_ge]
    have hc2m : col (step v ⟨2, by omega⟩ false) = false := by
      unfold col slabCoverCol v mkVert3
      rw [step_vcons_succ (i := ⟨1, by omega⟩), step_vcons_succ (i := ⟨0, by omega⟩), step_vcons_zero]
      simp [vcons, decide_eq_false hx_ge]
    have hc2p : col (step v ⟨2, by omega⟩ true) = false := by
      unfold col slabCoverCol v mkVert3
      rw [step_vcons_succ (i := ⟨1, by omega⟩), step_vcons_succ (i := ⟨0, by omega⟩), step_vcons_zero]
      simp [vcons, decide_eq_false hx_ge]
    refine ⟨hcv, ?_⟩
    unfold sameDeg sameDirDeg sameNbr
    rw [hfr3, listSum_cons, listSum_cons, listSum_cons, listSum_nil, Int.add_zero]
    rw [hcv, hc0m, hc0p, hc1m, hc1p, hc2m, hc2p]
    rfl
  -- Step 4: Bound boundary slice contributions (at most 4 slices x ∈ {0, a-1, a, n-1})
  let isBdry (x : Fin n) : Bool :=
    (x.val == 0) || (x.val + 1 == a) || (x.val == a) || (x.val + 1 == n)
  have hbdry_cnt : listSum (List.finRange n) (fun x => ind (isBdry x)) ≤ 4 := by
    have hpt : ∀ x : Fin n, ind (isBdry x) ≤
        ind (x.val == 0) + ind (x.val + 1 == a) + ind (x.val == a) + ind (x.val + 1 == n) := by
      intro x; unfold isBdry ind
      cases (x.val == 0) <;> cases (x.val + 1 == a) <;> cases (x.val == a) <;> cases (x.val + 1 == n) <;> decide
    have hle : listSum (List.finRange n) (fun x => ind (isBdry x)) ≤
        listSum (List.finRange n) (fun x => ind (x.val == 0) + ind (x.val + 1 == a) + ind (x.val == a) + ind (x.val + 1 == n)) := by
      have hdiff := listSum_nonneg (List.finRange n)
        (fun x => (ind (x.val == 0) + ind (x.val + 1 == a) + ind (x.val == a) + ind (x.val + 1 == n)) - ind (isBdry x))
        (fun x _ => by have := hpt x; omega)
      rw [listSum_sub] at hdiff; omega
    have hsingle : ∀ target : Fin n, listSum (List.finRange n) (fun x => ind (x.val == target.val)) = 1 := by
      intro target
      have h1 : listSum (List.finRange n) (fun x => ind (x.val == target.val)) =
          listSum (List.finRange n) (fun x => if target.val = x.val then 1 else 0) := by
        apply listSum_congr; intro x _
        by_cases h : target.val = x.val
        · simp [h, ind]
        · have hne : (x.val == target.val) = false := beq_false_of_ne (Ne.symm h)
          simp [h, hne, ind]
      rw [h1, listSum_finRange_eq]
    have h0 := hsingle ⟨0, hn_pos⟩
    have h1 := hsingle ⟨a - 1, by omega⟩
    have h2 := hsingle ⟨a, by omega⟩
    have h3 := hsingle ⟨n - 1, by omega⟩
    have heq1 : listSum (List.finRange n) (fun x => ind (x.val + 1 == a)) =
        listSum (List.finRange n) (fun x => ind (x.val == a - 1)) := by
      apply listSum_congr; intro x _
      by_cases h : x.val + 1 = a
      · have h' : x.val = a - 1 := by omega
        rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h']
      · have h' : x.val ≠ a - 1 := by omega
        rw [beq_false_of_ne h, beq_false_of_ne h']
    have heq3 : listSum (List.finRange n) (fun x => ind (x.val + 1 == n)) =
        listSum (List.finRange n) (fun x => ind (x.val == n - 1)) := by
      apply listSum_congr; intro x _
      by_cases h : x.val + 1 = n
      · have h' : x.val = n - 1 := by omega
        rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h']
      · have h' : x.val ≠ n - 1 := by omega
        rw [beq_false_of_ne h, beq_false_of_ne h']
    rw [listSum_add, listSum_add, listSum_add, heq1, heq3] at hle
    dsimp only [] at h0 h1 h2 h3
    omega
  -- Step 5: Blue error bound |bSqSum - l^2 * nBlue| ≤ 144 * n^2
  have hb_err : l * l * nBlue col - 144 * (n : Int) * (n : Int) ≤ bSqSum col ∧
      bSqSum col ≤ l * l * nBlue col + 144 * (n : Int) * (n : Int) := by
    have hdiff : bSqSum col - l * l * nBlue col =
        sumVerts (fun v => isBlue col v * (sameDeg col v * sameDeg col v - l * l)) := by
      unfold bSqSum nBlue
      rw [← sumVerts_const_mul, ← sumVerts_sub]
      apply sumVerts_congr; intro v
      grind
    have hbound : ∀ (sign : Int), (sign = 1 ∨ sign = -1) →
        sign * (bSqSum col - l * l * nBlue col) ≤ 144 * (n : Int) * (n : Int) := by
      intro sign hsign
      rw [hdiff, ← sumVerts_const_mul, sumVerts_3]
      have hslice : ∀ x : Fin n,
          listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
            sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l)))) ≤
          ind (isBdry x) * (36 * (n : Int) * (n : Int)) := by
        intro x
        by_cases hbx : isBdry x = true
        · have hind1 : ind true = 1 := rfl
          rw [hbx, hind1, Int.one_mul]
          have hpt : ∀ y z : Fin n,
              sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l)) ≤ 36 := by
            intro y z
            have ⟨h0, h1⟩ := sameDeg_bounds col (mkVert3 x y z)
            have hsq0 : 0 ≤ sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) := Int.mul_nonneg h0 h0
            have hsq1 : sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) ≤ 36 :=
              Int.mul_le_mul h1 h1 h0 (by omega)
            have hl_lo : 0 ≤ l := by omega
            have hl_hi : l ≤ 6 := by omega
            have hl0 : 0 ≤ l * l := Int.mul_nonneg hl_lo hl_lo
            have hl1 : l * l ≤ 36 := Int.mul_le_mul hl_hi hl_hi hl_lo (by omega)
            unfold isBlue ind
            rcases hsign with rfl | rfl <;> cases col (mkVert3 x y z) <;> simp <;> omega
          have hle_z : ∀ y : Fin n,
              listSum (List.finRange n) (fun z => sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l))) ≤
              36 * (n : Int) := by
            intro y
            have hd := listSum_nonneg (List.finRange n) (fun z => 36 - sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l)))
              (fun z _ => by have := hpt y z; omega)
            rw [listSum_sub, listSum_const, List.length_finRange] at hd
            have : (n : Int) * 36 = 36 * (n : Int) := Int.mul_comm _ _
            omega
          have hd := listSum_nonneg (List.finRange n) (fun y => 36 * (n : Int) -
              listSum (List.finRange n) (fun z => sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l))))
            (fun y _ => by have := hle_z y; omega)
          rw [listSum_sub, listSum_const, List.length_finRange] at hd
          have : (n : Int) * (36 * (n : Int)) = 36 * (n : Int) * (n : Int) := by grind
          omega
        · have hbf : isBdry x = false := by cases hb : isBdry x <;> simp_all
          have hind0 : ind false = 0 := rfl
          rw [hbf, hind0, Int.zero_mul]
          have hnot : x.val ≠ 0 ∧ x.val + 1 ≠ a ∧ x.val ≠ a ∧ x.val + 1 ≠ n := by
            unfold isBdry at hbf
            have h1 : (x.val == 0) = false := by cases h : (x.val == 0) <;> simp_all
            have h2 : (x.val + 1 == a) = false := by cases h : (x.val + 1 == a) <;> simp_all
            have h3 : (x.val == a) = false := by cases h : (x.val == a) <;> simp_all
            have h4 : (x.val + 1 == n) = false := by cases h : (x.val + 1 == n) <;> simp_all
            exact ⟨ne_of_beq_false h1, ne_of_beq_false h2, ne_of_beq_false h3, ne_of_beq_false h4⟩
          have hz : ∀ y z : Fin n,
              sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l)) = 0 := by
            intro y z
            by_cases hxa : x.val < a
            · have hd := hdeg_in_slab x y z (by omega) (by omega)
              dsimp only [] at hd
              rw [hd]
              unfold isBlue ind
              cases col (mkVert3 x y z) <;> simp
            · have ⟨hc, _⟩ := hdeg_out_slab x y z (by omega) (by have := x.isLt; omega)
              unfold isBlue ind
              rw [hc]; simp
          have h0 : listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
              sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l)))) = 0 := by
            have h1 : ∀ y : Fin n, listSum (List.finRange n) (fun z =>
                sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l))) = 0 := by
              intro y
              have h0z : listSum (List.finRange n) (fun z =>
                  sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l))) =
                  listSum (List.finRange n) (fun _ => 0) :=
                listSum_congr _ _ _ (fun z _ => hz y z)
              rw [h0z, listSum_const]; simp
            have h0y : listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
                sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l)))) =
                listSum (List.finRange n) (fun _ => 0) :=
              listSum_congr _ _ _ (fun y _ => h1 y)
            rw [h0y, listSum_const]; simp
          omega
      have htot := listSum_nonneg (List.finRange n) (fun x =>
          ind (isBdry x) * (36 * (n : Int) * (n : Int)) -
          listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
            sign * (isBlue col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) - l * l)))))
        (fun x _ => by have := hslice x; omega)
      rw [listSum_sub] at htot
      have hpull : listSum (List.finRange n) (fun x => ind (isBdry x) * (36 * (n : Int) * (n : Int))) =
          (36 * (n : Int) * (n : Int)) * listSum (List.finRange n) (fun x => ind (isBdry x)) := by
        rw [← listSum_const_mul]
        exact listSum_congr _ _ _ (fun x _ => Int.mul_comm _ _)
      rw [hpull] at htot
      have h4 : (36 * (n : Int) * (n : Int)) * listSum (List.finRange n) (fun x => ind (isBdry x)) ≤
          (36 * (n : Int) * (n : Int)) * 4 :=
        Int.mul_le_mul_of_nonneg_left hbdry_cnt (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
      have h144 : (36 * (n : Int) * (n : Int)) * 4 = 144 * (n : Int) * (n : Int) := by grind
      omega
    have hpos := hbound 1 (Or.inl rfl)
    have hneg := hbound (-1) (Or.inr rfl)
    omega
  -- Step 6: Red error bound |rSqSum - 6 * l * nRed| ≤ 144 * n^2
  have hr_err : 6 * l * nRed col - 144 * (n : Int) * (n : Int) ≤ rSqSum col ∧
      rSqSum col ≤ 6 * l * nRed col + 144 * (n : Int) * (n : Int) := by
    -- Ideal value: 36 on x ≥ a, 0 on x < a; total ideal sum = 36 * (n - a) * n^2 = 6 * l * nRed
    have hideal_eq : sumVerts (fun v : Vert 3 n => ind (decide (a ≤ (v ⟨0, by omega⟩).val)) * 36) = 6 * l * nRed col := by
      rw [sumVerts_3]
      have hinner : ∀ x : Fin n,
          listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
            ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36)) =
          ind (decide (a ≤ x.val)) * (36 * (n : Int) * (n : Int)) := by
        intro x
        have hy : ∀ y : Fin n,
            listSum (List.finRange n) (fun z => ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36) =
            (n : Int) * (ind (decide (a ≤ x.val)) * 36) := by
          intro y
          have hconst : listSum (List.finRange n) (fun z => ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36) =
              listSum (List.finRange n) (fun _ => ind (decide (a ≤ x.val)) * 36) :=
            listSum_congr _ _ _ (fun z _ => rfl)
          rw [hconst, listSum_const, List.length_finRange]
        rw [listSum_congr _ _ _ (fun y _ => hy y), listSum_const, List.length_finRange]
        grind
      rw [listSum_congr _ _ _ (fun x _ => hinner x)]
      have hpull : listSum (List.finRange n) (fun x => ind (decide (a ≤ x.val)) * (36 * (n : Int) * (n : Int))) =
          (36 * (n : Int) * (n : Int)) * listSum (List.finRange n) (fun x => ind (decide (a ≤ x.val))) := by
        rw [← listSum_const_mul]
        exact listSum_congr _ _ _ (fun x _ => Int.mul_comm _ _)
      have hge_cnt : listSum (List.finRange n) (fun x => ind (decide (a ≤ x.val))) = (n : Int) - (a : Int) := by
        have hcomp : listSum (List.finRange n) (fun x => ind (decide (a ≤ x.val)) + ind (decide (x.val < a))) = (n : Int) := by
          have h1 : listSum (List.finRange n) (fun x => ind (decide (a ≤ x.val)) + ind (decide (x.val < a))) =
              listSum (List.finRange n) (fun _ => 1) := by
            apply listSum_congr; intro x _
            by_cases h : x.val < a
            · have hge : ¬(a ≤ x.val) := by omega
              simp [decide_eq_true h, decide_eq_false hge, ind]
            · have hge : a ≤ x.val := by omega
              simp [decide_eq_false h, decide_eq_true hge, ind]
          rw [h1, listSum_const, List.length_finRange, Int.mul_one]
        rw [listSum_add, count_lt_finRange (by omega)] at hcomp
        omega
      rw [hpull, hge_cnt]
      -- Verify 36 * n^2 * (n - a) = 6 * l * nRed col using 2 * nRed = n^3, 2a(q-1) = qn, r(q-1) = 6
      have h2r : 2 * nRed col = (n : Int) * (n : Int) * (n : Int) := by
        have hpow : ((n ^ 3 : Nat) : Int) = (n : Int) * (n : Int) * (n : Int) := by
          have : n ^ 3 = n * n * n := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
          rw [this, Int.natCast_mul, Int.natCast_mul]
        unfold IsBalanced at hbal; omega
      have hbal_int : 2 * (a : Int) * ((q - 1 : Nat) : Int) = (q : Int) * (n : Int) := by
        have h := congrArg (Nat.cast (R := Int)) hbal_eq
        simpa [Int.natCast_mul] using h
      have hrq_int : (r : Int) * ((q - 1 : Nat) : Int) = 6 := by
        have h := congrArg (Nat.cast (R := Int)) hr_q
        simpa [Int.natCast_mul] using h
      have hq_int : ((q - 1 : Nat) : Int) = (q : Int) - 1 := by omega
      have hmul_q := poly_ideal_red ((q - 1 : Nat) : Int) (q : Int) (n : Int) (a : Int) (r : Int) (nRed col)
        h2r hbal_int hrq_int hq_int
      have hpos_f : (0 : Int) < 2 * ((q - 1 : Nat) : Int) := by omega
      have hdiff0 : 2 * ((q - 1 : Nat) : Int) *
          (36 * (n : Int) * (n : Int) * ((n : Int) - (a : Int)) - 6 * l * nRed col) = 0 := by
        rw [Int.mul_sub]; dsimp only [l]; omega
      rcases Int.mul_eq_zero.mp hdiff0 with h0 | h0
      · omega
      · omega
    have hdiff : rSqSum col - 6 * l * nRed col =
        sumVerts (fun v => isRed col v * (sameDeg col v * sameDeg col v) -
          ind (decide (a ≤ (v ⟨0, by omega⟩).val)) * 36) := by
      rw [← hideal_eq]
      unfold rSqSum
      rw [← sumVerts_sub]
    have hbound : ∀ (sign : Int), (sign = 1 ∨ sign = -1) →
        sign * (rSqSum col - 6 * l * nRed col) ≤ 144 * (n : Int) * (n : Int) := by
      intro sign hsign
      rw [hdiff, ← sumVerts_const_mul, sumVerts_3]
      have hslice : ∀ x : Fin n,
          listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
            sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
              ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36))) ≤
          ind (isBdry x) * (36 * (n : Int) * (n : Int)) := by
        intro x
        by_cases hbx : isBdry x = true
        · have hind1 : ind true = 1 := rfl
          rw [hbx, hind1, Int.one_mul]
          have hpt : ∀ y z : Fin n,
              sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
                ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36) ≤ 36 := by
            intro y z
            have ⟨h0, h1⟩ := sameDeg_bounds col (mkVert3 x y z)
            have hsq0 : 0 ≤ sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) := Int.mul_nonneg h0 h0
            have hsq1 : sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) ≤ 36 :=
              Int.mul_le_mul h1 h1 h0 (by omega)
            unfold isRed ind
            rcases hsign with rfl | rfl <;> cases col (mkVert3 x y z) <;>
              cases decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val) <;> simp <;> omega
          have hle_z : ∀ y : Fin n,
              listSum (List.finRange n) (fun z =>
                sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
                  ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36)) ≤ 36 * (n : Int) := by
            intro y
            have hd := listSum_nonneg (List.finRange n) (fun z => 36 -
                sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
                  ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36))
              (fun z _ => by have := hpt y z; omega)
            rw [listSum_sub, listSum_const, List.length_finRange] at hd
            have : (n : Int) * 36 = 36 * (n : Int) := Int.mul_comm _ _
            omega
          have hd := listSum_nonneg (List.finRange n) (fun y => 36 * (n : Int) -
              listSum (List.finRange n) (fun z =>
                sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
                  ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36)))
            (fun y _ => by have := hle_z y; omega)
          rw [listSum_sub, listSum_const, List.length_finRange] at hd
          have : (n : Int) * (36 * (n : Int)) = 36 * (n : Int) * (n : Int) := by grind
          omega
        · have hbf : isBdry x = false := by cases hb : isBdry x <;> simp_all
          have hind0 : ind false = 0 := rfl
          rw [hbf, hind0, Int.zero_mul]
          have hnot : x.val ≠ 0 ∧ x.val + 1 ≠ a ∧ x.val ≠ a ∧ x.val + 1 ≠ n := by
            unfold isBdry at hbf
            have h1 : (x.val == 0) = false := by cases h : (x.val == 0) <;> simp_all
            have h2 : (x.val + 1 == a) = false := by cases h : (x.val + 1 == a) <;> simp_all
            have h3 : (x.val == a) = false := by cases h : (x.val == a) <;> simp_all
            have h4 : (x.val + 1 == n) = false := by cases h : (x.val + 1 == n) <;> simp_all
            exact ⟨ne_of_beq_false h1, ne_of_beq_false h2, ne_of_beq_false h3, ne_of_beq_false h4⟩
          have hz : ∀ y z : Fin n,
              sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
                ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36) = 0 := by
            intro y z
            by_cases hxa : x.val < a
            · have hd := hdeg_in_slab x y z (by omega) (by omega)
              dsimp only [] at hd
              rw [hd]
              have hge : ¬(a ≤ x.val) := by omega
              change sign * (isRed col (mkVert3 x y z) * ((if col (mkVert3 x y z) then l else 0) * (if col (mkVert3 x y z) then l else 0)) -
                ind (decide (a ≤ x.val)) * 36) = 0
              rw [decide_eq_false hge]
              unfold isRed ind
              cases col (mkVert3 x y z) <;> simp
            · have ⟨hc, hd⟩ := hdeg_out_slab x y z (by omega) (by have := x.isLt; omega)
              have hge : a ≤ x.val := by omega
              change sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
                ind (decide (a ≤ x.val)) * 36) = 0
              rw [hd, decide_eq_true hge]
              unfold isRed ind
              rw [hc]; simp
          have h0 : listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
              sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
                ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36))) = 0 := by
            have h1 : ∀ y : Fin n, listSum (List.finRange n) (fun z =>
                sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
                  ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36)) = 0 := by
              intro y
              have h0z : listSum (List.finRange n) (fun z =>
                  sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
                    ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36)) =
                  listSum (List.finRange n) (fun _ => 0) :=
                listSum_congr _ _ _ (fun z _ => hz y z)
              rw [h0z, listSum_const]; simp
            have h0y : listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
                sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
                  ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36))) =
                listSum (List.finRange n) (fun _ => 0) :=
              listSum_congr _ _ _ (fun y _ => h1 y)
            rw [h0y, listSum_const]; simp
          omega
      have htot := listSum_nonneg (List.finRange n) (fun x =>
          ind (isBdry x) * (36 * (n : Int) * (n : Int)) -
          listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
            sign * (isRed col (mkVert3 x y z) * (sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) -
              ind (decide (a ≤ (mkVert3 x y z ⟨0, by omega⟩).val)) * 36))))
        (fun x _ => by have := hslice x; omega)
      rw [listSum_sub] at htot
      have hpull : listSum (List.finRange n) (fun x => ind (isBdry x) * (36 * (n : Int) * (n : Int))) =
          (36 * (n : Int) * (n : Int)) * listSum (List.finRange n) (fun x => ind (isBdry x)) := by
        rw [← listSum_const_mul]
        exact listSum_congr _ _ _ (fun x _ => Int.mul_comm _ _)
      rw [hpull] at htot
      have h4 : (36 * (n : Int) * (n : Int)) * listSum (List.finRange n) (fun x => ind (isBdry x)) ≤
          (36 * (n : Int) * (n : Int)) * 4 :=
        Int.mul_le_mul_of_nonneg_left hbdry_cnt (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
      have h144 : (36 * (n : Int) * (n : Int)) * 4 = 144 * (n : Int) * (n : Int) := by grind
      omega
    have hpos := hbound 1 (Or.inl rfl)
    have hneg := hbound (-1) (Or.inr rfl)
    omega
  exact ⟨hbal, hr_err, hb_err⟩

/-! ### Explicit Instantiations for All Extreme Points of `C_3` -/

/-- **Extreme Point `(1/2, 1/4)`** (`l = 3, r = 3, q = 3`, weights `(1, 1, 1)` on `T_{12m}^3`, `a = 9m`):
`IsBalanced` and `|p_R - 1/2| ≤ 8/(12m)`, `|p_B - 1/4| ≤ 8/(12m)`. -/
theorem extreme_1_2_1_4 (m : Nat) (hm : 1 ≤ m) :
    let n := 12 * m
    let col := slabCoverCol n (9 * m) 3 1 1 1
    IsBalanced col ∧
    (18 * nRed col - 144 * (n : Int) * (n : Int) ≤ rSqSum col ∧
     rSqSum col ≤ 18 * nRed col + 144 * (n : Int) * (n : Int)) ∧
    (9 * nBlue col - 144 * (n : Int) * (n : Int) ≤ bSqSum col ∧
     bSqSum col ≤ 9 * nBlue col + 144 * (n : Int) * (n : Int)) := by
  have h := slabCover_main (n := 12 * m) (a := 9 * m) (q := 3) (c0 := 1) (c1 := 1) (c2 := 1)
    (r := 3) (m := 4 * m) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by omega)
    (fun off => by
      have hmod : ∀ z : Nat, (off + 1 * z) % 3 = (off % 3 + 1 * z) % 3 := by
        intro z; omega
      have hcong : listSum (List.finRange 3) (fun z => ind ((off + 1 * z.val) % 3 != 0)) =
          listSum (List.finRange 3) (fun z => ind ((off % 3 + 1 * z.val) % 3 != 0)) :=
        listSum_congr _ _ _ (fun z _ => by rw [hmod])
      rw [hcong]
      have hcases : off % 3 = 0 ∨ off % 3 = 1 ∨ off % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h2]; decide)
    (by decide)
    (fun rem hlt hne => by
      have : rem = 1 ∨ rem = 2 := by omega
      rcases this with rfl | rfl <;> decide)
  exact h

/-- **Extreme Point `(2/3, 4/9)`** (`l = 4, r = 2, q = 4`, weights `(1, 2, 3)` on `T_{12m}^3`, `a = 8m`):
`IsBalanced` and `|p_R - 2/3| ≤ 8/(12m)`, `|p_B - 4/9| ≤ 8/(12m)`. -/
theorem extreme_2_3_4_9 (m : Nat) (hm : 1 ≤ m) :
    let n := 12 * m
    let col := slabCoverCol n (8 * m) 4 1 2 3
    IsBalanced col ∧
    (24 * nRed col - 144 * (n : Int) * (n : Int) ≤ rSqSum col ∧
     rSqSum col ≤ 24 * nRed col + 144 * (n : Int) * (n : Int)) ∧
    (16 * nBlue col - 144 * (n : Int) * (n : Int) ≤ bSqSum col ∧
     bSqSum col ≤ 16 * nBlue col + 144 * (n : Int) * (n : Int)) := by
  have h := slabCover_main (n := 12 * m) (a := 8 * m) (q := 4) (c0 := 1) (c1 := 2) (c2 := 3)
    (r := 2) (m := 3 * m) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by omega)
    (fun off => by
      have hmod : ∀ z : Nat, (off + 3 * z) % 4 = (off % 4 + 3 * z) % 4 := by
        intro z; omega
      have hcong : listSum (List.finRange 4) (fun z => ind ((off + 3 * z.val) % 4 != 0)) =
          listSum (List.finRange 4) (fun z => ind ((off % 4 + 3 * z.val) % 4 != 0)) :=
        listSum_congr _ _ _ (fun z _ => by rw [hmod])
      rw [hcong]
      have hcases : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h3]; decide)
    (by decide)
    (fun rem hlt hne => by
      have : rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
      rcases this with rfl | rfl | rfl <;> decide)
  exact h

/-- **Extreme Point `(5/6, 25/36)`** (`l = 5, r = 1, q = 7`, weights `(1, 2, 3)` on `T_{84m}^3`, `a = 49m`):
`IsBalanced` and `|p_R - 5/6| ≤ 8/(84m)`, `|p_B - 25/36| ≤ 8/(84m)`. -/
theorem extreme_5_6_25_36 (m : Nat) (hm : 1 ≤ m) :
    let n := 84 * m
    let col := slabCoverCol n (49 * m) 7 1 2 3
    IsBalanced col ∧
    (30 * nRed col - 144 * (n : Int) * (n : Int) ≤ rSqSum col ∧
     rSqSum col ≤ 30 * nRed col + 144 * (n : Int) * (n : Int)) ∧
    (25 * nBlue col - 144 * (n : Int) * (n : Int) ≤ bSqSum col ∧
     bSqSum col ≤ 25 * nBlue col + 144 * (n : Int) * (n : Int)) := by
  have h := slabCover_main (n := 84 * m) (a := 49 * m) (q := 7) (c0 := 1) (c1 := 2) (c2 := 3)
    (r := 1) (m := 12 * m) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by omega)
    (fun off => by
      have hmod : ∀ z : Nat, (off + 3 * z) % 7 = (off % 7 + 3 * z) % 7 := by
        intro z; omega
      have hcong : listSum (List.finRange 7) (fun z => ind ((off + 3 * z.val) % 7 != 0)) =
          listSum (List.finRange 7) (fun z => ind ((off % 7 + 3 * z.val) % 7 != 0)) :=
        listSum_congr _ _ _ (fun z _ => by rw [hmod])
      rw [hcong]
      have hcases : off % 7 = 0 ∨ off % 7 = 1 ∨ off % 7 = 2 ∨ off % 7 = 3 ∨
                    off % 7 = 4 ∨ off % 7 = 5 ∨ off % 7 = 6 := by omega
      rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h3]; decide
      · rw [h4]; decide
      · rw [h5]; decide
      · rw [h6]; decide)
    (by decide)
    (fun rem hlt hne => by
      have : rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  exact h

/-- **Extreme Point `(1, 1)`**: Half-torus colouring of `T_{2m}^3` (`x < m` Blue, `x ≥ m` Red):
`IsBalanced` and `36 * nRed - 144 * n^2 ≤ rSqSum ≤ 36 * nRed`, `36 * nBlue - 144 * n^2 ≤ bSqSum ≤ 36 * nBlue`. -/
def halfTorusCol (m : Nat) (v : Vert 3 (2 * m)) : Bool :=
  decide ((v ⟨0, by omega⟩).val < m)

theorem extreme_1_1 (m : Nat) (hm : 2 ≤ m) :
    let n := 2 * m
    let col := halfTorusCol m
    IsBalanced col ∧
    (36 * nRed col - 144 * (n : Int) * (n : Int) ≤ rSqSum col ∧ rSqSum col ≤ 36 * nRed col) ∧
    (36 * nBlue col - 144 * (n : Int) * (n : Int) ≤ bSqSum col ∧ bSqSum col ≤ 36 * nBlue col) := by
  intro n col
  have hn_pos : 0 < n := by omega
  have hnBlue : nBlue col = (m : Int) * (n : Int) * (n : Int) := by
    unfold nBlue
    rw [sumVerts_3]
    have hinner : ∀ x : Fin n,
        listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z => isBlue col (mkVert3 x y z))) =
        ind (decide (x.val < m)) * ((n : Int) * (n : Int)) := by
      intro x
      have hy : ∀ y : Fin n, listSum (List.finRange n) (fun z => isBlue col (mkVert3 x y z)) =
          (n : Int) * ind (decide (x.val < m)) := by
        intro y
        have hconst : listSum (List.finRange n) (fun z => isBlue col (mkVert3 x y z)) =
            listSum (List.finRange n) (fun _ => ind (decide (x.val < m))) :=
          listSum_congr _ _ _ (fun z _ => rfl)
        rw [hconst, listSum_const, List.length_finRange]
      rw [listSum_congr _ _ _ (fun y _ => hy y), listSum_const, List.length_finRange]
      grind
    rw [listSum_congr _ _ _ (fun x _ => hinner x)]
    have hpull : listSum (List.finRange n) (fun x => ind (decide (x.val < m)) * ((n : Int) * (n : Int))) =
        ((n : Int) * (n : Int)) * listSum (List.finRange n) (fun x => ind (decide (x.val < m))) := by
      rw [← listSum_const_mul]
      exact listSum_congr _ _ _ (fun x _ => Int.mul_comm _ _)
    rw [hpull, count_lt_finRange (by omega)]
    grind
  have hbal : IsBalanced col := by
    have htot := nRed_add_nBlue col
    unfold IsBalanced
    have hpow : ((n ^ 3 : Nat) : Int) = 2 * ((m : Int) * (n : Int) * (n : Int)) := by
      have : n ^ 3 = 2 * (m * n * n) := by
        dsimp [n]; rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; grind
      rw [this]; grind
    rw [hnBlue] at htot
    change nRed col + (m : Int) * (n : Int) * (n : Int) = ((n ^ 3 : Nat) : Int) at htot
    omega
  have ⟨_, hRmax⟩ := rSqSum_bounds col
  have ⟨_, hBmax⟩ := bSqSum_bounds col
  have hRmax' : rSqSum col ≤ 36 * nRed col := hRmax
  have hBmax' : bSqSum col ≤ 36 * nBlue col := hBmax
  -- Interior vertices (x ∉ {0, m-1, m, 2m-1}) have sameDeg = 6
  let isBdry (x : Fin n) : Bool :=
    (x.val == 0) || (x.val + 1 == m) || (x.val == m) || (x.val + 1 == n)
  have hbdry_cnt : listSum (List.finRange n) (fun x => ind (isBdry x)) ≤ 4 := by
    have hpt : ∀ x : Fin n, ind (isBdry x) ≤
        ind (x.val == 0) + ind (x.val + 1 == m) + ind (x.val == m) + ind (x.val + 1 == n) := by
      intro x; unfold isBdry ind
      cases (x.val == 0) <;> cases (x.val + 1 == m) <;> cases (x.val == m) <;> cases (x.val + 1 == n) <;> decide
    have hle : listSum (List.finRange n) (fun x => ind (isBdry x)) ≤
        listSum (List.finRange n) (fun x => ind (x.val == 0) + ind (x.val + 1 == m) + ind (x.val == m) + ind (x.val + 1 == n)) := by
      have hdiff := listSum_nonneg (List.finRange n)
        (fun x => (ind (x.val == 0) + ind (x.val + 1 == m) + ind (x.val == m) + ind (x.val + 1 == n)) - ind (isBdry x))
        (fun x _ => by have := hpt x; omega)
      rw [listSum_sub] at hdiff; omega
    have hsingle : ∀ target : Fin n, listSum (List.finRange n) (fun x => ind (x.val == target.val)) = 1 := by
      intro target
      have h1 : listSum (List.finRange n) (fun x => ind (x.val == target.val)) =
          listSum (List.finRange n) (fun x => if target.val = x.val then 1 else 0) := by
        apply listSum_congr; intro x _
        by_cases h : target.val = x.val
        · simp [h, ind]
        · have hne : (x.val == target.val) = false := beq_false_of_ne (Ne.symm h)
          simp [h, hne, ind]
      rw [h1, listSum_finRange_eq]
    have h0 := hsingle ⟨0, hn_pos⟩
    have h1 := hsingle ⟨m - 1, by omega⟩
    have h2 := hsingle ⟨m, by omega⟩
    have h3 := hsingle ⟨n - 1, by omega⟩
    have heq1 : listSum (List.finRange n) (fun x => ind (x.val + 1 == m)) =
        listSum (List.finRange n) (fun x => ind (x.val == m - 1)) := by
      apply listSum_congr; intro x _
      by_cases h : x.val + 1 = m
      · have h' : x.val = m - 1 := by omega
        have b1 : (x.val + 1 == m) = true := beq_iff_eq.mpr h
        have b2 : (x.val == m - 1) = true := beq_iff_eq.mpr h'
        rw [b1, b2]
      · have h' : x.val ≠ m - 1 := by omega
        rw [beq_false_of_ne h, beq_false_of_ne h']
    have heq3 : listSum (List.finRange n) (fun x => ind (x.val + 1 == n)) =
        listSum (List.finRange n) (fun x => ind (x.val == n - 1)) := by
      apply listSum_congr; intro x _
      by_cases h : x.val + 1 = n
      · have h' : x.val = n - 1 := by omega
        have b1 : (x.val + 1 == n) = true := beq_iff_eq.mpr h
        have b2 : (x.val == n - 1) = true := beq_iff_eq.mpr h'
        rw [b1, b2]
      · have h' : x.val ≠ n - 1 := by omega
        rw [beq_false_of_ne h, beq_false_of_ne h']
    rw [listSum_add, listSum_add, listSum_add, heq1, heq3] at hle
    dsimp only [] at h0 h1 h2 h3
    omega
  have hint_deg : ∀ (x y z : Fin n), isBdry x = false → sameDeg col (mkVert3 x y z) = 6 := by
    intro x y z hbf
    have hnot : x.val ≠ 0 ∧ x.val + 1 ≠ m ∧ x.val ≠ m ∧ x.val + 1 ≠ n := by
      unfold isBdry at hbf
      have h1 : (x.val == 0) = false := by cases h : (x.val == 0) <;> simp_all
      have h2 : (x.val + 1 == m) = false := by cases h : (x.val + 1 == m) <;> simp_all
      have h3 : (x.val == m) = false := by cases h : (x.val == m) <;> simp_all
      have h4 : (x.val + 1 == n) = false := by cases h : (x.val + 1 == n) <;> simp_all
      exact ⟨ne_of_beq_false h1, ne_of_beq_false h2, ne_of_beq_false h3, ne_of_beq_false h4⟩
    have hxm : (shiftCoord x false).val = x.val - 1 := by
      change (x.val + (n - 1)) % n = x.val - 1
      have : x.val + (n - 1) = (x.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hxp : (shiftCoord x true).val = x.val + 1 := by
      change (x.val + 1) % n = x.val + 1
      exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
    have hsame : ∀ (i : Fin 3) (pos : Bool), col (step (mkVert3 x y z) i pos) = col (mkVert3 x y z) := by
      intro i pos
      have hcases : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
        rcases i with ⟨iv, hv⟩
        have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hcases with rfl | rfl | rfl
      · unfold col halfTorusCol mkVert3
        rw [step_vcons_zero]
        simp only [vcons, dite_true]
        cases pos
        · rw [hxm]
          by_cases h : x.val < m
          · rw [decide_eq_true h, decide_eq_true (by omega)]
          · rw [decide_eq_false h, decide_eq_false (by omega)]
        · rw [hxp]
          by_cases h : x.val < m
          · rw [decide_eq_true h, decide_eq_true (by omega)]
          · rw [decide_eq_false h, decide_eq_false (by omega)]
      · unfold col halfTorusCol mkVert3
        rw [step_vcons_succ (i := ⟨0, by omega⟩), step_vcons_zero]; rfl
      · unfold col halfTorusCol mkVert3
        rw [step_vcons_succ (i := ⟨1, by omega⟩), step_vcons_succ (i := ⟨0, by omega⟩), step_vcons_zero]; rfl
    have hfr3 : List.finRange 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := rfl
    unfold sameDeg sameDirDeg sameNbr
    rw [hfr3, listSum_cons, listSum_cons, listSum_cons, listSum_nil, Int.add_zero]
    simp [hsame, ind]
  -- Bound 36 * nRed - rSqSum ≤ 144 * n^2 and 36 * nBlue - bSqSum ≤ 144 * n^2
  have hdef : ∀ (indF : Vert 3 n → Int), (∀ v, 0 ≤ indF v ∧ indF v ≤ 1) →
      sumVerts (fun v => indF v * (36 - sameDeg col v * sameDeg col v)) ≤ 144 * (n : Int) * (n : Int) := by
    intro indF hind
    rw [sumVerts_3]
    have hslice : ∀ x : Fin n,
        listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
          indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)))) ≤
        ind (isBdry x) * (36 * (n : Int) * (n : Int)) := by
      intro x
      by_cases hbx : isBdry x = true
      · rw [hbx]; unfold ind; simp only [ite_true, Int.one_mul]
        have hpt : ∀ y z : Fin n,
            indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) ≤ 36 := by
          intro y z
          have ⟨h0, h1⟩ := sameDeg_bounds col (mkVert3 x y z)
          have hsq0 : 0 ≤ sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) := Int.mul_nonneg h0 h0
          have hsq1 : sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z) ≤ 36 :=
            Int.mul_le_mul h1 h1 h0 (by omega)
          have ⟨hi0, hi1⟩ := hind (mkVert3 x y z)
          have hmul : indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) ≤
              1 * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)) :=
            Int.mul_le_mul_of_nonneg_right hi1 (by omega)
          omega
        have hle_z : ∀ y : Fin n,
            listSum (List.finRange n) (fun z => indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z))) ≤
            36 * (n : Int) := by
          intro y
          have hd := listSum_nonneg (List.finRange n) (fun z => 36 - indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)))
            (fun z _ => by have := hpt y z; omega)
          rw [listSum_sub, listSum_const, List.length_finRange] at hd
          have : (n : Int) * 36 = 36 * (n : Int) := Int.mul_comm _ _
          omega
        have hd := listSum_nonneg (List.finRange n) (fun y => 36 * (n : Int) -
            listSum (List.finRange n) (fun z => indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z))))
          (fun y _ => by have := hle_z y; omega)
        rw [listSum_sub, listSum_const, List.length_finRange] at hd
        have : (n : Int) * (36 * (n : Int)) = 36 * (n : Int) * (n : Int) := by grind
        omega
      · have hbf : isBdry x = false := by cases hb : isBdry x <;> simp_all
        rw [hbf]; unfold ind; simp only [Bool.false_eq_true, ite_false, Int.zero_mul]
        have h0 : listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
            indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)))) = 0 := by
          have h1 : ∀ y : Fin n, listSum (List.finRange n) (fun z =>
              indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z))) = 0 := by
            intro y
            have h0z : listSum (List.finRange n) (fun z =>
                indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z))) =
                listSum (List.finRange n) (fun _ => 0) :=
              listSum_congr _ _ _ (fun z _ => by rw [hint_deg x y z hbf]; simp)
            rw [h0z, listSum_const]; simp
          have h0y : listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
              indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)))) =
              listSum (List.finRange n) (fun _ => 0) :=
            listSum_congr _ _ _ (fun y _ => h1 y)
          rw [h0y, listSum_const]; simp
        omega
    have htot := listSum_nonneg (List.finRange n) (fun x =>
        ind (isBdry x) * (36 * (n : Int) * (n : Int)) -
        listSum (List.finRange n) (fun y => listSum (List.finRange n) (fun z =>
          indF (mkVert3 x y z) * (36 - sameDeg col (mkVert3 x y z) * sameDeg col (mkVert3 x y z)))))
      (fun x _ => by have := hslice x; omega)
    rw [listSum_sub] at htot
    have hpull : listSum (List.finRange n) (fun x => ind (isBdry x) * (36 * (n : Int) * (n : Int))) =
        (36 * (n : Int) * (n : Int)) * listSum (List.finRange n) (fun x => ind (isBdry x)) := by
      rw [← listSum_const_mul]
      exact listSum_congr _ _ _ (fun x _ => Int.mul_comm _ _)
    rw [hpull] at htot
    have h4 : (36 * (n : Int) * (n : Int)) * listSum (List.finRange n) (fun x => ind (isBdry x)) ≤
        (36 * (n : Int) * (n : Int)) * 4 :=
      Int.mul_le_mul_of_nonneg_left hbdry_cnt (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
    have h144 : (36 * (n : Int) * (n : Int)) * 4 = 144 * (n : Int) * (n : Int) := by grind
    omega
  have hRlo : 36 * nRed col - 144 * (n : Int) * (n : Int) ≤ rSqSum col := by
    have h := hdef (isRed col) (fun v => by unfold isRed ind; cases col v <;> decide)
    have hexp : sumVerts (fun v => isRed col v * (36 - sameDeg col v * sameDeg col v)) =
        36 * nRed col - rSqSum col := by
      unfold nRed rSqSum
      rw [← sumVerts_const_mul, ← sumVerts_sub]
      apply sumVerts_congr; intro v
      rw [Int.mul_sub, Int.mul_comm (isRed col v) 36]
    rw [hexp] at h; omega
  have hBlo : 36 * nBlue col - 144 * (n : Int) * (n : Int) ≤ bSqSum col := by
    have h := hdef (isBlue col) (fun v => by unfold isBlue ind; cases col v <;> decide)
    have hexp : sumVerts (fun v => isBlue col v * (36 - sameDeg col v * sameDeg col v)) =
        36 * nBlue col - bSqSum col := by
      unfold nBlue bSqSum
      rw [← sumVerts_const_mul, ← sumVerts_sub]
      apply sumVerts_congr; intro v
      rw [Int.mul_sub, Int.mul_comm (isBlue col v) 36]
    rw [hexp] at h; omega
  exact ⟨hbal, ⟨hRlo, hRmax'⟩, ⟨hBlo, hBmax'⟩⟩

end TorusAsymmetry
