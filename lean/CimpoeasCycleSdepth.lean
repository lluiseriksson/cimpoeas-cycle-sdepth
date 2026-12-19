/-
  CimpoeasCycleSdepth.lean

  Pure-Init Lean 4.36.0 formalization of the complete combinatorial resolution of
  Mircea Cimpoeas, "On the Stanley depth of edge ideals of line and cyclic graphs",
  Rom. J. Math. Comput. Sci. 5(1) (2015), 70-75 (arXiv:1411.0624v6), Conjecture 1.12:

  For every k >= 3 (i.e., every n = 3k + 1 >= 10), the independence complex I(C_{3k+1})
  of the cycle graph C_{3k+1} admits an exact Boolean interval partition whose minimum
  upper-endpoint cardinality is exactly k + 1 = ceil((3k+1)/3).

  Also formalizes:
    - Stefan's theorem: I(P_m) admits an exact partition of depth >= (m + 2) / 3 for all m.
    - Theorem A: I(P_{3k-2}) \ {A_k} has exact partition depth = k for all k >= 3.
    - Theorem B: I(P_{3k})   \ {B_k} has exact partition depth = k + 1 for all k >= 3.
    - Small cycle obstructions: no exact partition of I(C_4) has depth >= 2, and no exact
      partition of I(C_7) has depth >= 3 (via the Cimpoeas alpha-vector identity).

  Zero imports beyond Init. Zero sorry. Zero native_decide. Zero custom axioms.
  Author: Lluis Eriksson (2026)
-/

namespace CimpoeasCycleSdepth

-- ============================================================================
-- Section 0: Bitmask Sets, Intervals, Popcount, and Exact Partitions
-- ============================================================================

/-- Subset relation on finite subsets of `Nat` encoded as binary bitmasks. -/
def isSub (a b : Nat) : Prop :=
  ∀ i : Nat, a.testBit i = true → b.testBit i = true

/-- Boolean subset test. -/
def isSubB (a b : Nat) : Bool :=
  (a &&& b) == a

theorem isSubB_eq_true_iff (a b : Nat) : isSubB a b = true ↔ isSub a b := by
  unfold isSubB isSub
  constructor
  · intro h i hi
    have heq : a &&& b = a := eq_of_beq h
    have ht : (a &&& b).testBit i = a.testBit i := congrArg (fun x => x.testBit i) heq
    rw [Nat.testBit_and, hi, Bool.true_and] at ht
    exact ht
  · intro h
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · simp [h i ha]

/-- Membership in the Boolean interval `[F, G]`. -/
def inInt (p : Nat × Nat) (s : Nat) : Prop :=
  isSub p.1 s ∧ isSub s p.2

/-- Boolean membership test in `[F, G]`. -/
def inIntB (p : Nat × Nat) (s : Nat) : Bool :=
  isSubB p.1 s && isSubB s p.2

theorem inIntB_eq_true_iff (p : Nat × Nat) (s : Nat) : inIntB p s = true ↔ inInt p s := by
  simp [inIntB, inInt, isSubB_eq_true_iff]

/-- Low-`m`-bit mask `2^m - 1`. -/
def lowMask (m : Nat) : Nat := 2 ^ m - 1

theorem testBit_lowMask (m i : Nat) : (lowMask m).testBit i = decide (i < m) := by
  unfold lowMask
  rw [Nat.testBit_two_pow_sub_one]

/-- Projection of `s` onto bits `< m`. -/
def truncBits (m s : Nat) : Nat := s &&& lowMask m

theorem testBit_truncBits (m s i : Nat) :
    (truncBits m s).testBit i = if i < m then s.testBit i else false := by
  unfold truncBits
  rw [Nat.testBit_and, testBit_lowMask]
  by_cases h : i < m <;> simp [h]

theorem truncBits_eq_self {m s : Nat} (h : ∀ i, i ≥ m → s.testBit i = false) :
    truncBits m s = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_truncBits]
  by_cases hlt : i < m
  · simp [hlt]
  · simp [hlt, h i (by omega)]

/-- Number of set bits strictly below `m`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, s => popcount m s + if s.testBit m then 1 else 0

theorem popcount_mono {m a b : Nat} (h : isSub a b) : popcount m a ≤ popcount m b := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [popcount]
    cases ha : a.testBit m
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    · have hb : b.testBit m = true := h m ha
      simp only [hb, ↓reduceIte]
      exact Nat.add_le_add_right ih 1

theorem popcount_congr {m a b : Nat} (h : ∀ i, i < m → a.testBit i = b.testBit i) :
    popcount m a = popcount m b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [popcount, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem popcount_zero (m : Nat) : popcount m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [popcount, ih]

theorem popcount_or_disjoint {m a b : Nat}
    (hdisj : ∀ i, i < m → ¬ (a.testBit i = true ∧ b.testBit i = true)) :
    popcount m (a ||| b) = popcount m a + popcount m b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [popcount]
    have hprev := ih (fun i hi => hdisj i (Nat.lt_succ_of_lt hi))
    have hcur := hdisj m (Nat.lt_succ_self m)
    rw [hprev, Nat.testBit_or]
    cases ha : a.testBit m <;> cases hb : b.testBit m
    · simp
    · simp; omega
    · simp; omega
    · exfalso; exact hcur ⟨ha, hb⟩

theorem popcount_eq_of_le_bound {m1 m2 s : Nat} (hle : m1 ≤ m2)
    (hbound : ∀ i, i ≥ m1 → s.testBit i = false) :
    popcount m2 s = popcount m1 s := by
  induction m2 with
  | zero =>
    have : m1 = 0 := by omega
    subst this; rfl
  | succ m2 ih =>
    by_cases hm : m1 = m2 + 1
    · subst hm; rfl
    · simp only [popcount, ih (by omega), hbound m2 (by omega)]
      simp

theorem testBit_eq_false_of_lt {x i : Nat} (h : x < 2 ^ i) : x.testBit i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  simp

theorem testBit_one_shiftLeft (b j : Nat) :
    (1 <<< b).testBit j = decide (j = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : j = b
  · subst h; simp
  · simp only [h, decide_false]
    by_cases hge : j ≥ b
    · simp only [hge, decide_true, Bool.true_and]
      apply testBit_eq_false_of_lt
      have h1 : 1 ≤ j - b := by omega
      have : 2 ≤ 2 ^ (j - b) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (j - b) := Nat.pow_le_pow_right (by omega) h1
      omega
    · simp [hge]

theorem testBit_one_shl_eq {b i : Nat} (h : (1 <<< b).testBit i = true) : i = b := by
  rw [testBit_one_shiftLeft] at h
  exact of_decide_eq_true h

theorem testBit_one_eq {i : Nat} (h : (1 : Nat).testBit i = true) : i = 0 := by
  rw [show (1 : Nat) = 1 <<< 0 by rfl] at h
  exact testBit_one_shl_eq h

theorem fin_get_map {α β : Type} (f : α → β) (L : List α) (i : Fin (L.map f).length)
    (hi : i.val < L.length) :
    (L.map f).get i = f (L.get ⟨i.val, hi⟩) := by
  rw [List.get_eq_getElem, List.getElem_map, List.get_eq_getElem]

theorem popcount_bit {m b : Nat} (hb : b < m) : popcount m (1 <<< b) = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [popcount, testBit_one_shiftLeft]
    by_cases h : b = m
    · subst h
      have hz : popcount b (1 <<< b) = 0 := by
        rw [← popcount_zero b]
        apply popcount_congr
        intro i hi
        rw [testBit_one_shiftLeft, Nat.zero_testBit]
        have : i ≠ b := by omega
        simp [this]
      simp [hz]
    · have hlt : b < m := by omega
      have hne : m ≠ b := by omega
      simp [ih hlt, hne]

theorem popcount_shiftLeft_add (m r s : Nat) :
    popcount (m + r) (s <<< r) = popcount m s := by
  induction m with
  | zero =>
    simp only [Nat.zero_add]
    have h0 : popcount r (s <<< r) = popcount r 0 := by
      apply popcount_congr
      intro i hi
      rw [Nat.testBit_shiftLeft, Nat.zero_testBit]
      have : ¬ (i ≥ r) := by omega
      simp [this]
    rw [h0, popcount_zero]; rfl
  | succ m ih =>
    have heq : m + 1 + r = (m + r) + 1 := by omega
    rw [heq]
    simp only [popcount, ih]
    have hbit : (s <<< r).testBit (m + r) = s.testBit m := by
      rw [Nat.testBit_shiftLeft]
      have hge : m + r ≥ r := by omega
      have hsub : m + r - r = m := by omega
      simp [hge, hsub]
    rw [hbit]

theorem isSub_or {a b c d : Nat} (h1 : isSub a b) (h2 : isSub c d) :
    isSub (a ||| c) (b ||| d) := by
  intro i hi
  rw [Nat.testBit_or] at hi ⊢
  rcases Bool.or_eq_true_iff.mp hi with ha | hc
  · exact Bool.or_eq_true_iff.mpr (Or.inl (h1 i ha))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (h2 i hc))

theorem isSub_shiftLeft {a b r : Nat} (h : isSub a b) : isSub (a <<< r) (b <<< r) := by
  intro i hi
  rw [Nat.testBit_shiftLeft] at hi ⊢
  cases hge : decide (i ≥ r)
  · simp [hge] at hi
  · simp [hge] at hi ⊢
    exact h (i - r) hi

-- ============================================================================
-- Section 1: Graph Independence Predicates and Special Sets A_k, B_k
-- ============================================================================

/-- Independent set of the path graph `P_m` on vertex set `{0, ..., m-1}`. -/
def isIndepPath (m s : Nat) : Prop :=
  (∀ i, s.testBit i = true → i < m) ∧
  (∀ i, ¬ (s.testBit i = true ∧ s.testBit (i + 1) = true))

/-- Independent set of the cycle graph `C_n` on vertex set `{0, ..., n-1}`. -/
def isIndepCycle (n s : Nat) : Prop :=
  isIndepPath n s ∧ ¬ (s.testBit 0 = true ∧ s.testBit (n - 1) = true)

theorem isIndepPath_bound {m s i : Nat} (h : isIndepPath m s) (hi : i ≥ m) :
    s.testBit i = false := by
  cases hs : s.testBit i
  · rfl
  · have := h.1 i hs; omega

theorem isIndepPath_of_sub {m s g : Nat} (hsub : isSub s g) (hg : isIndepPath m g) :
    isIndepPath m s :=
  ⟨fun i hi => hg.1 i (hsub i hi), fun i ⟨h1, h2⟩ => hg.2 i ⟨hsub i h1, hsub (i + 1) h2⟩⟩

theorem isIndepCycle_of_sub {n s g : Nat} (hsub : isSub s g) (hg : isIndepCycle n g) :
    isIndepCycle n s :=
  ⟨isIndepPath_of_sub hsub hg.1, fun ⟨h1, h2⟩ => hg.2 ⟨hsub 0 h1, hsub (n - 1) h2⟩⟩

theorem isIndepPath_trunc {m m' s : Nat} (_hle : m' ≤ m) (_h : isIndepPath m s) :
    isIndepPath m' (truncBits m' s) := by
  constructor
  · intro i hi
    rw [testBit_truncBits] at hi
    by_cases hlt : i < m'
    · exact hlt
    · simp [hlt] at hi
  · intro i ⟨h1, h2⟩
    rw [testBit_truncBits] at h1 h2
    by_cases hlt1 : i < m'
    · by_cases hlt2 : i + 1 < m'
      · simp [hlt1] at h1; simp [hlt2] at h2; exact _h.2 i ⟨h1, h2⟩
      · simp [hlt2] at h2
    · simp [hlt1] at h1

theorem isIndepPath_restrict {m1 m2 s : Nat} (h : isIndepPath m1 s)
    (hb : ∀ i, i ≥ m2 → s.testBit i = false) : isIndepPath m2 s := by
  constructor
  · intro i hi
    cases Nat.lt_or_ge i m2 with
    | inl hlt => exact hlt
    | inr hge => rw [hb i hge] at hi; cases hi
  · exact h.2

theorem isIndepPath_shiftRight {m r s : Nat} (h : isIndepPath (m + r) s) :
    isIndepPath m (s >>> r) := by
  constructor
  · intro i hi
    rw [Nat.testBit_shiftRight] at hi
    have := h.1 (r + i) hi; omega
  · intro i ⟨h1, h2⟩
    rw [Nat.testBit_shiftRight] at h1 h2
    have heq : r + (i + 1) = (r + i) + 1 := by omega
    rw [heq] at h2
    exact h.2 (r + i) ⟨h1, h2⟩

theorem isIndepPath_of_split {m M s : Nat} (hle : m ≤ M)
    (hlow : isIndepPath m (truncBits m s))
    (hhigh : ∀ i, i ≥ m → s.testBit i = true → i < M)
    (hno_adj_hi : ∀ i, i ≥ m → ¬ (s.testBit i = true ∧ s.testBit (i + 1) = true))
    (hseam : m = 0 ∨ ¬ (s.testBit (m - 1) = true ∧ s.testBit m = true)) :
    isIndepPath M s := by
  constructor
  · intro i hi
    by_cases hlt : i < m
    · omega
    · exact hhigh i (by omega) hi
  · intro i ⟨h1, h2⟩
    by_cases hlt1 : i + 1 < m
    · apply hlow.2 i
      rw [testBit_truncBits, testBit_truncBits]
      simp [show i < m by omega, hlt1, h1, h2]
    · by_cases heq : i + 1 = m
      · rcases hseam with hm0 | hns
        · omega
        · have hi : i = m - 1 := by omega
          subst hi
          rw [show m - 1 + 1 = m by omega] at h2
          exact hns ⟨h1, h2⟩
      · exact hno_adj_hi i (by omega) ⟨h1, h2⟩

/-- The unique size-`k` maximal independent set `A_k = {0, 3, ..., 3k-3}` of `P_{3k-2}` (0-indexed). -/
def maskA : Nat → Nat
  | 0 => 0
  | k + 1 => maskA k ||| (1 <<< (3 * k))

theorem testBit_maskA (k i : Nat) :
    (maskA k).testBit i = decide (i < 3 * k ∧ i % 3 = 0) := by
  induction k with
  | zero => simp [maskA]
  | succ k ih =>
    simp only [maskA, Nat.testBit_or, ih, testBit_one_shiftLeft]
    by_cases h : i = 3 * k
    · subst h; simp
    · simp only [h, decide_false, Bool.or_false]
      by_cases hlt : i < 3 * k
      · simp [hlt, show i < 3 * (k + 1) by omega]
      · simp only [hlt, false_and, decide_false]
        symm; apply decide_eq_false; intro ⟨ha, hb⟩; omega

/-- The unique size-`k` maximal independent set `B_k = {1, 4, ..., 3k-2}` of `P_{3k}` (0-indexed). -/
def maskB : Nat → Nat
  | 0 => 0
  | k + 1 => maskB k ||| (1 <<< (3 * k + 1))

theorem testBit_maskB (k i : Nat) :
    (maskB k).testBit i = decide (i < 3 * k ∧ i % 3 = 1) := by
  induction k with
  | zero => simp [maskB]
  | succ k ih =>
    simp only [maskB, Nat.testBit_or, ih, testBit_one_shiftLeft]
    by_cases h : i = 3 * k + 1
    · subst h; simp; omega
    · simp only [h, decide_false, Bool.or_false]
      by_cases hlt : i < 3 * k
      · simp [hlt, show i < 3 * (k + 1) by omega]
      · simp only [hlt, false_and, decide_false]
        symm; apply decide_eq_false; intro ⟨ha, hb⟩; omega

theorem maskA_isIndep (k : Nat) : isIndepPath (3 * k - 2) (maskA k) := by
  constructor
  · intro i hi
    rw [testBit_maskA] at hi
    have ⟨h1, h2⟩ := of_decide_eq_true hi
    omega
  · intro i ⟨h1, h2⟩
    rw [testBit_maskA] at h1 h2
    have ⟨_, hm1⟩ := of_decide_eq_true h1
    have ⟨_, hm2⟩ := of_decide_eq_true h2
    omega

theorem maskB_isIndep (k : Nat) : isIndepPath (3 * k) (maskB k) := by
  constructor
  · intro i hi
    rw [testBit_maskB] at hi
    exact (of_decide_eq_true hi).1
  · intro i ⟨h1, h2⟩
    rw [testBit_maskB] at h1 h2
    have ⟨_, hm1⟩ := of_decide_eq_true h1
    have ⟨_, hm2⟩ := of_decide_eq_true h2
    omega

theorem maskB_shiftRight1 (k : Nat) : maskB k >>> 1 = maskA k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, testBit_maskB, testBit_maskA]
  by_cases h : 1 + i < 3 * k ∧ (1 + i) % 3 = 1
  · have h' : i < 3 * k ∧ i % 3 = 0 := by omega
    simp [h, h']
  · have h' : ¬ (i < 3 * k ∧ i % 3 = 0) := by omega
    simp [h, h']

theorem popcount_maskB (k : Nat) : popcount (3 * k) (maskB k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hdisj : ∀ i, i < 3 * (k + 1) → ¬ ((maskB k).testBit i = true ∧ (1 <<< (3 * k + 1)).testBit i = true) := by
      intro i _ ⟨h1, h2⟩
      rw [testBit_maskB] at h1
      rw [testBit_one_shiftLeft] at h2
      have := (of_decide_eq_true h1).1
      have := of_decide_eq_true h2
      omega
    simp only [maskB]
    rw [popcount_or_disjoint hdisj]
    rw [popcount_eq_of_le_bound (by omega : 3 * k ≤ 3 * (k + 1)) (fun i hi => by
      rw [testBit_maskB]; simp [show ¬(i < 3 * k) by omega])]
    rw [ih, popcount_bit (by omega)]

-- ============================================================================
-- Section 2: Exact Boolean Interval Partition Structure & Combinators
-- ============================================================================

/-- Exact Boolean interval partition of `S` with minimum upper-endpoint cardinality `>= d`
    (counted over vertices `< m`). -/
structure ExactPartition (m : Nat) (S : Nat → Prop) (d : Nat) where
  intervals : List (Nat × Nat)
  valid_sub : ∀ p ∈ intervals, isSub p.1 p.2
  valid_size : ∀ p ∈ intervals, popcount m p.2 ≥ d
  sound : ∀ p ∈ intervals, ∀ s, inInt p s → S s
  complete : ∀ s, S s → ∃ p ∈ intervals, inInt p s
  disjoint : ∀ i j : Fin intervals.length, i ≠ j →
    ∀ s, inInt (intervals.get i) s → inInt (intervals.get j) s → False

def liftList (addF addG : Nat) (L : List (Nat × Nat)) : List (Nat × Nat) :=
  L.map (fun p => (p.1 ||| addF, p.2 ||| addG))

def shiftList (r : Nat) (L : List (Nat × Nat)) : List (Nat × Nat) :=
  L.map (fun p => (p.1 <<< r, p.2 <<< r))

theorem mem_liftList_iff {addF addG : Nat} {L : List (Nat × Nat)} {q : Nat × Nat} :
    q ∈ liftList addF addG L ↔ ∃ p ∈ L, q = (p.1 ||| addF, p.2 ||| addG) := by
  simp [liftList, eq_comm]

theorem mem_shiftList_iff {r : Nat} {L : List (Nat × Nat)} {q : Nat × Nat} :
    q ∈ shiftList r L ↔ ∃ p ∈ L, q = (p.1 <<< r, p.2 <<< r) := by
  simp [shiftList, eq_comm]

/-- Disjoint union of two exact partitions over the same ambient bound `m`. -/
def unionPart {m : Nat} {S1 S2 T : Nat → Prop} {d1 d2 d : Nat}
    (P1 : ExactPartition m S1 d1) (P2 : ExactPartition m S2 d2)
    (hd1 : d1 ≥ d) (hd2 : d2 ≥ d)
    (hdisj : ∀ s, S1 s → S2 s → False)
    (hcover : ∀ s, T s ↔ S1 s ∨ S2 s) :
    ExactPartition m T d where
  intervals := P1.intervals ++ P2.intervals
  valid_sub := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · exact P1.valid_sub p h1
    · exact P2.valid_sub p h2
  valid_size := fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · exact Nat.le_trans hd1 (P1.valid_size p h1)
    · exact Nat.le_trans hd2 (P2.valid_size p h2)
  sound := fun p hp s hs => (hcover s).mpr <| by
    rcases List.mem_append.mp hp with h1 | h2
    · exact Or.inl (P1.sound p h1 s hs)
    · exact Or.inr (P2.sound p h2 s hs)
  complete := fun s hs => by
    rcases (hcover s).mp hs with h1 | h2
    · rcases P1.complete s h1 with ⟨p, hp, hsp⟩
      exact ⟨p, List.mem_append_left _ hp, hsp⟩
    · rcases P2.complete s h2 with ⟨p, hp, hsp⟩
      exact ⟨p, List.mem_append_right _ hp, hsp⟩
  disjoint := fun i j hne s hsi hsj => by
    by_cases hi : i.val < P1.intervals.length <;> by_cases hj : j.val < P1.intervals.length
    · have hgi : (P1.intervals ++ P2.intervals).get i = P1.intervals.get ⟨i.val, hi⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hi]
      have hgj : (P1.intervals ++ P2.intervals).get j = P1.intervals.get ⟨j.val, hj⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hj]
      rw [hgi] at hsi; rw [hgj] at hsj
      exact P1.disjoint ⟨i.val, hi⟩ ⟨j.val, hj⟩
        (fun heq => hne (Fin.ext (by have hv : (⟨i.val, hi⟩ : Fin P1.intervals.length).val = (⟨j.val, hj⟩ : Fin P1.intervals.length).val := congrArg Fin.val heq; exact hv))) s hsi hsj
    · have hgi : (P1.intervals ++ P2.intervals).get i = P1.intervals.get ⟨i.val, hi⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hi]
      have hge : P1.intervals.length ≤ j.val := Nat.le_of_not_lt hj
      have hj' : j.val - P1.intervals.length < P2.intervals.length := by
        have := j.isLt; simp [List.length_append] at this; omega
      have hgj : (P1.intervals ++ P2.intervals).get j = P2.intervals.get ⟨j.val - P1.intervals.length, hj'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hge]
      rw [hgi] at hsi; rw [hgj] at hsj
      exact hdisj s (P1.sound _ (List.get_mem _ _) s hsi) (P2.sound _ (List.get_mem _ _) s hsj)
    · have hge : P1.intervals.length ≤ i.val := Nat.le_of_not_lt hi
      have hi' : i.val - P1.intervals.length < P2.intervals.length := by
        have := i.isLt; simp [List.length_append] at this; omega
      have hgi : (P1.intervals ++ P2.intervals).get i = P2.intervals.get ⟨i.val - P1.intervals.length, hi'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hge]
      have hgj : (P1.intervals ++ P2.intervals).get j = P1.intervals.get ⟨j.val, hj⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hj]
      rw [hgi] at hsi; rw [hgj] at hsj
      exact hdisj s (P1.sound _ (List.get_mem _ _) s hsj) (P2.sound _ (List.get_mem _ _) s hsi)
    · have hgei : P1.intervals.length ≤ i.val := Nat.le_of_not_lt hi
      have hgej : P1.intervals.length ≤ j.val := Nat.le_of_not_lt hj
      have hi' : i.val - P1.intervals.length < P2.intervals.length := by
        have := i.isLt; simp [List.length_append] at this; omega
      have hj' : j.val - P1.intervals.length < P2.intervals.length := by
        have := j.isLt; simp [List.length_append] at this; omega
      have hgi : (P1.intervals ++ P2.intervals).get i = P2.intervals.get ⟨i.val - P1.intervals.length, hi'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hgei]
      have hgj : (P1.intervals ++ P2.intervals).get j = P2.intervals.get ⟨j.val - P1.intervals.length, hj'⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hgej]
      rw [hgi] at hsi; rw [hgj] at hsj
      have hne' : (⟨i.val - P1.intervals.length, hi'⟩ : Fin P2.intervals.length) ≠
          ⟨j.val - P1.intervals.length, hj'⟩ := by
        intro heq
        have hv : i.val - P1.intervals.length = j.val - P1.intervals.length := congrArg Fin.val heq
        exact hne (Fin.ext (by omega))
      exact P2.disjoint ⟨i.val - P1.intervals.length, hi'⟩ ⟨j.val - P1.intervals.length, hj'⟩ hne' s hsi hsj

/-- Single-interval exact partition `[f, g]`. -/
def singletonIntPart {m : Nat} {T : Nat → Prop} {d : Nat} (f g : Nat)
    (hsub : isSub f g) (hsize : popcount m g ≥ d)
    (hiff : ∀ s, T s ↔ inInt (f, g) s) :
    ExactPartition m T d where
  intervals := [(f, g)]
  valid_sub := fun p hp => by simp at hp; subst hp; exact hsub
  valid_size := fun p hp => by simp at hp; subst hp; exact hsize
  sound := fun p hp s hs => by simp at hp; subst hp; exact (hiff s).mpr hs
  complete := fun s hs => ⟨(f, g), by simp, (hiff s).mp hs⟩
  disjoint := fun i j hne => by
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    exact absurd (Fin.ext (by omega)) hne

/-- Universal lift combinator: extends an exact partition on bits `< m` by OR-ing `(addF, addG)`
    supported on `[m, M)`. -/
def liftPart {m M : Nat} {S T : Nat → Prop} {d d' : Nat}
    (addF addG : Nat)
    (hle : m ≤ M)
    (hsub_add : isSub addF addG)
    (hadd_high : ∀ i, addG.testBit i = true → m ≤ i ∧ i < M)
    (hS_bound : ∀ s, S s → ∀ i, i ≥ m → s.testBit i = false)
    (hsize : d + popcount M addG ≥ d')
    (P : ExactPartition m S d)
    (hT_iff : ∀ s, T s ↔
      (∀ i, addF.testBit i = true → s.testBit i = true) ∧
      (∀ i, i ≥ m → s.testBit i = true → addG.testBit i = true) ∧
      S (truncBits m s)) :
    ExactPartition M T d' where
  intervals := liftList addF addG P.intervals
  valid_sub := fun q hq => by
    rcases mem_liftList_iff.mp hq with ⟨p, hp, rfl⟩
    exact isSub_or (P.valid_sub p hp) hsub_add
  valid_size := fun q hq => by
    rcases mem_liftList_iff.mp hq with ⟨p, hp, rfl⟩
    have hsp : S p.2 := P.sound p hp p.2 ⟨P.valid_sub p hp, fun _ h => h⟩
    have hdisj : ∀ i, i < M → ¬ (p.2.testBit i = true ∧ addG.testBit i = true) := by
      intro i _ ⟨h1, h2⟩
      have hm := (hadd_high i h2).1
      have := hS_bound p.2 hsp i hm; rw [this] at h1; cases h1
    rw [popcount_or_disjoint hdisj, popcount_eq_of_le_bound hle (hS_bound p.2 hsp)]
    exact Nat.le_trans hsize (Nat.add_le_add_right (P.valid_size p hp) _)
  sound := fun q hq s hs => by
    rcases mem_liftList_iff.mp hq with ⟨p, hp, rfl⟩
    apply (hT_iff s).mpr
    refine ⟨fun i hi => hs.1 i (by rw [Nat.testBit_or, hi, Bool.or_true]),
            fun i hi hsi => ?_,
            P.sound p hp (truncBits m s) ⟨?_, ?_⟩⟩
    · have ht := hs.2 i hsi
      rw [Nat.testBit_or] at ht
      have hsp : S p.2 := P.sound p hp p.2 ⟨P.valid_sub p hp, fun _ h => h⟩
      rw [hS_bound p.2 hsp i hi, Bool.false_or] at ht
      exact ht
    · intro i hi
      rw [testBit_truncBits]
      have hlt : i < m := by
        cases Nat.lt_or_ge i m with
        | inl h => exact h
        | inr hge =>
          have hsp : S p.1 := P.sound p hp p.1 ⟨fun _ h => h, P.valid_sub p hp⟩
          have := hS_bound p.1 hsp i hge; rw [this] at hi; cases hi
      simp [hlt]
      exact hs.1 i (by rw [Nat.testBit_or, hi]; rfl)
    · intro i hi
      rw [testBit_truncBits] at hi
      by_cases hlt : i < m
      · simp [hlt] at hi
        have ht := hs.2 i hi
        rw [Nat.testBit_or] at ht
        rcases Bool.or_eq_true_iff.mp ht with hp2 | ha
        · exact hp2
        · exfalso; have := (hadd_high i ha).1; omega
      · simp [hlt] at hi
  complete := fun s hs => by
    rcases (hT_iff s).mp hs with ⟨hF, hG, hSt⟩
    rcases P.complete (truncBits m s) hSt with ⟨p, hp, hpt⟩
    refine ⟨(p.1 ||| addF, p.2 ||| addG), mem_liftList_iff.mpr ⟨p, hp, rfl⟩, ⟨?_, ?_⟩⟩
    · intro i hi
      rw [Nat.testBit_or] at hi
      rcases Bool.or_eq_true_iff.mp hi with hp1 | ha
      · have hlt : i < m := by
          cases Nat.lt_or_ge i m with
          | inl h => exact h
          | inr hge =>
            have hsp : S p.1 := P.sound p hp p.1 ⟨fun _ h => h, P.valid_sub p hp⟩
            have := hS_bound p.1 hsp i hge; rw [this] at hp1; cases hp1
        have := hpt.1 i hp1
        rw [testBit_truncBits] at this; simp [hlt] at this; exact this
      · exact hF i ha
    · intro i hi
      rw [Nat.testBit_or]
      by_cases hlt : i < m
      · apply Bool.or_eq_true_iff.mpr; left
        apply hpt.2 i; rw [testBit_truncBits]; simp [hlt, hi]
      · exact Bool.or_eq_true_iff.mpr (Or.inr (hG i (by omega) hi))
  disjoint := fun i j hne s hsi hsj => by
    have hi' : i.val < P.intervals.length := by simpa [liftList] using i.isLt
    have hj' : j.val < P.intervals.length := by simpa [liftList] using j.isLt
    have hgi : (liftList addF addG P.intervals).get i =
        ((P.intervals.get ⟨i.val, hi'⟩).1 ||| addF, (P.intervals.get ⟨i.val, hi'⟩).2 ||| addG) :=
      fin_get_map (fun p : Nat × Nat => (p.1 ||| addF, p.2 ||| addG)) P.intervals i hi'
    have hgj : (liftList addF addG P.intervals).get j =
        ((P.intervals.get ⟨j.val, hj'⟩).1 ||| addF, (P.intervals.get ⟨j.val, hj'⟩).2 ||| addG) :=
      fin_get_map (fun p : Nat × Nat => (p.1 ||| addF, p.2 ||| addG)) P.intervals j hj'
    rw [hgi] at hsi; rw [hgj] at hsj
    have hto : ∀ p ∈ P.intervals, inInt (p.1 ||| addF, p.2 ||| addG) s → inInt p (truncBits m s) := by
      intro p hp hsp
      refine ⟨?_, ?_⟩
      · intro k hk
        rw [testBit_truncBits]
        have hlt : k < m := by
          cases Nat.lt_or_ge k m with
          | inl h => exact h
          | inr hge =>
            have hS : S p.1 := P.sound p hp p.1 ⟨fun _ h => h, P.valid_sub p hp⟩
            have := hS_bound p.1 hS k hge; rw [this] at hk; cases hk
        simp [hlt]
        exact hsp.1 k (by rw [Nat.testBit_or, hk]; rfl)
      · intro k hk
        rw [testBit_truncBits] at hk
        by_cases hlt : k < m
        · simp [hlt] at hk
          have ht := hsp.2 k hk
          rw [Nat.testBit_or] at ht
          rcases Bool.or_eq_true_iff.mp ht with hp2 | ha
          · exact hp2
          · exfalso; have := (hadd_high k ha).1; omega
        · simp [hlt] at hk
    exact P.disjoint ⟨i.val, hi'⟩ ⟨j.val, hj'⟩
      (fun heq => hne (Fin.ext (by have hv : (⟨i.val, hi'⟩ : Fin P.intervals.length).val = (⟨j.val, hj'⟩ : Fin P.intervals.length).val := congrArg Fin.val heq; exact hv)))
      (truncBits m s) (hto _ (List.get_mem _ _) hsi) (hto _ (List.get_mem _ _) hsj)

/-- Shift an exact partition left by `r` bits. -/
def shiftPart {m : Nat} {S T : Nat → Prop} {d : Nat} (r : Nat)
    (P : ExactPartition m S d)
    (hT_iff : ∀ s, T s ↔ (∀ i, i < r → s.testBit i = false) ∧ S (s >>> r)) :
    ExactPartition (m + r) T d where
  intervals := shiftList r P.intervals
  valid_sub := fun q hq => by
    rcases mem_shiftList_iff.mp hq with ⟨p, hp, rfl⟩
    exact isSub_shiftLeft (P.valid_sub p hp)
  valid_size := fun q hq => by
    rcases mem_shiftList_iff.mp hq with ⟨p, hp, rfl⟩
    rw [popcount_shiftLeft_add]
    exact P.valid_size p hp
  sound := fun q hq s hs => by
    rcases mem_shiftList_iff.mp hq with ⟨p, hp, rfl⟩
    apply (hT_iff s).mpr
    refine ⟨?_, P.sound p hp (s >>> r) ⟨?_, ?_⟩⟩
    · intro i hi
      cases hsi : s.testBit i
      · rfl
      · have := hs.2 i hsi
        rw [Nat.testBit_shiftLeft] at this
        simp [show ¬(i ≥ r) by omega] at this
    · intro i hi
      rw [Nat.testBit_shiftRight]
      apply hs.1 (r + i)
      rw [Nat.testBit_shiftLeft]
      simp [show r + i ≥ r by omega, show r + i - r = i by omega, hi]
    · intro i hi
      rw [Nat.testBit_shiftRight] at hi
      have := hs.2 (r + i) hi
      rw [Nat.testBit_shiftLeft] at this
      simp [show r + i ≥ r by omega, show r + i - r = i by omega] at this
      exact this
  complete := fun s hs => by
    rcases (hT_iff s).mp hs with ⟨hlow, hSr⟩
    rcases P.complete (s >>> r) hSr with ⟨p, hp, hpr⟩
    refine ⟨(p.1 <<< r, p.2 <<< r), mem_shiftList_iff.mpr ⟨p, hp, rfl⟩, ⟨?_, ?_⟩⟩
    · intro i hi
      rw [Nat.testBit_shiftLeft] at hi
      by_cases hge : i ≥ r
      · simp [hge] at hi
        have := hpr.1 (i - r) hi
        rw [Nat.testBit_shiftRight] at this
        rw [show r + (i - r) = i by omega] at this; exact this
      · simp [hge] at hi
    · intro i hi
      rw [Nat.testBit_shiftLeft]
      by_cases hge : i ≥ r
      · simp [hge]
        apply hpr.2 (i - r)
        rw [Nat.testBit_shiftRight]
        rw [show r + (i - r) = i by omega]; exact hi
      · exfalso; have := hlow i (by omega); rw [this] at hi; cases hi
  disjoint := fun i j hne s hsi hsj => by
    have hi' : i.val < P.intervals.length := by simpa [shiftList] using i.isLt
    have hj' : j.val < P.intervals.length := by simpa [shiftList] using j.isLt
    have hgi : (shiftList r P.intervals).get i =
        ((P.intervals.get ⟨i.val, hi'⟩).1 <<< r, (P.intervals.get ⟨i.val, hi'⟩).2 <<< r) :=
      fin_get_map (fun p : Nat × Nat => (p.1 <<< r, p.2 <<< r)) P.intervals i hi'
    have hgj : (shiftList r P.intervals).get j =
        ((P.intervals.get ⟨j.val, hj'⟩).1 <<< r, (P.intervals.get ⟨j.val, hj'⟩).2 <<< r) :=
      fin_get_map (fun p : Nat × Nat => (p.1 <<< r, p.2 <<< r)) P.intervals j hj'
    rw [hgi] at hsi; rw [hgj] at hsj
    have hto : ∀ p : Nat × Nat, inInt (p.1 <<< r, p.2 <<< r) s → inInt p (s >>> r) := by
      intro p hsp
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rw [Nat.testBit_shiftRight]
        apply hsp.1 (r + k)
        rw [Nat.testBit_shiftLeft]
        simp [show r + k ≥ r by omega, show r + k - r = k by omega, hk]
      · rw [Nat.testBit_shiftRight] at hk
        have := hsp.2 (r + k) hk
        rw [Nat.testBit_shiftLeft] at this
        simp [show r + k ≥ r by omega, show r + k - r = k by omega] at this
        exact this
    exact P.disjoint ⟨i.val, hi'⟩ ⟨j.val, hj'⟩
      (fun heq => hne (Fin.ext (by have hv : (⟨i.val, hi'⟩ : Fin P.intervals.length).val = (⟨j.val, hj'⟩ : Fin P.intervals.length).val := congrArg Fin.val heq; exact hv)))
      (s >>> r) (hto _ hsi) (hto _ hsj)

/-- Transport an exact partition along a pointwise predicate equivalence. -/
def transportPart {m : Nat} {S T : Nat → Prop} {d : Nat}
    (P : ExactPartition m S d) (hiff : ∀ s, S s ↔ T s) : ExactPartition m T d where
  intervals := P.intervals
  valid_sub := P.valid_sub
  valid_size := P.valid_size
  sound := fun p hp s hs => (hiff s).mp (P.sound p hp s hs)
  complete := fun s hs => P.complete s ((hiff s).mpr hs)
  disjoint := P.disjoint

-- ============================================================================
-- Section 3: Kernel-Checked Finite Base-Case Verifier (NO native_decide!)
-- ============================================================================

/-- Binary-tree quantifier over all `m`-bit numbers extending `acc`. -/
def allBits : Nat → Nat → (Nat → Bool) → Bool
  | 0, acc, f => f acc
  | m + 1, acc, f => allBits m acc f && allBits m (acc ||| (1 <<< m)) f

theorem allBits_sound (m acc : Nat) (f : Nat → Bool)
    (h : allBits m acc f = true) (s : Nat)
    (hs : ∀ i, i ≥ m → s.testBit i = acc.testBit i)
    (hacc : ∀ i, i < m → acc.testBit i = false) :
    f s = true := by
  induction m generalizing acc with
  | zero =>
    simp only [allBits] at h
    have heq : s = acc := Nat.eq_of_testBit_eq (fun i => hs i (Nat.zero_le i))
    rw [heq]; exact h
  | succ m ih =>
    simp only [allBits, Bool.and_eq_true] at h
    cases hsm : s.testBit m
    · apply ih acc h.1
      · intro i hi
        by_cases he : i = m
        · subst he; rw [hsm, hacc i (Nat.lt_succ_self i)]
        · exact hs i (by omega)
      · intro i hi; exact hacc i (Nat.lt_succ_of_lt hi)
    · apply ih (acc ||| (1 <<< m)) h.2
      · intro i hi
        rw [Nat.testBit_or, testBit_one_shiftLeft]
        by_cases he : i = m
        · subst he; simp [hsm]
        · simp [he, hs i (by omega)]
      · intro i hi
        rw [Nat.testBit_or, testBit_one_shiftLeft]
        simp [hacc i (Nat.lt_succ_of_lt hi), show i ≠ m by omega]

/-- Count how many intervals in `P` contain `s`. -/
def countCov (P : List (Nat × Nat)) (s : Nat) : Nat :=
  P.foldl (fun acc p => if inIntB p s then acc + 1 else acc) 0

theorem countCov_eq_zero_iff (P : List (Nat × Nat)) (s : Nat) :
    countCov P s = 0 ↔ ∀ p ∈ P, ¬ inInt p s := by
  have hgen : ∀ (L : List (Nat × Nat)) (a : Nat),
      L.foldl (fun acc p => if inIntB p s then acc + 1 else acc) a = 0 ↔
      a = 0 ∧ ∀ p ∈ L, ¬ inInt p s := by
    intro L
    induction L with
    | nil => intro a; simp
    | cons p ps ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih]
      cases hb : inIntB p s
      · have hnot : ¬ inInt p s := by
          intro h; have := (inIntB_eq_true_iff p s).mpr h; rw [this] at hb; cases hb
        simp [hnot]
      · have hin : inInt p s := (inIntB_eq_true_iff p s).mp hb
        constructor
        · intro ⟨he, _⟩; exact absurd he (Nat.succ_ne_zero a)
        · intro ⟨_, hall⟩; exact absurd hin (hall p (List.mem_cons_self ..))
  have := hgen P 0
  simpa [countCov] using this

theorem countCov_eq_one_iff (P : List (Nat × Nat)) (s : Nat) :
    countCov P s = 1 ↔ (∃ p ∈ P, inInt p s) ∧
      (∀ i j : Fin P.length, i ≠ j → inInt (P.get i) s → inInt (P.get j) s → False) := by
  have hgen : ∀ (L : List (Nat × Nat)) (a : Nat),
      L.foldl (fun acc p => if inIntB p s then acc + 1 else acc) a ≥ a := by
    intro L
    induction L with
    | nil => intro a; exact Nat.le_refl a
    | cons p ps ih =>
      intro a; simp only [List.foldl_cons]
      cases inIntB p s
      · exact ih a
      · exact Nat.le_trans (Nat.le_succ a) (ih (a + 1))
  have hzero_gen : ∀ (L : List (Nat × Nat)) (a : Nat),
      L.foldl (fun acc p => if inIntB p s then acc + 1 else acc) a = a ↔
      ∀ p ∈ L, ¬ inInt p s := by
    intro L
    induction L with
    | nil => intro a; simp
    | cons p ps ih =>
      intro a; simp only [List.foldl_cons]
      cases hb : inIntB p s
      · have hnot : ¬ inInt p s := by
          intro h; have := (inIntB_eq_true_iff p s).mpr h; rw [this] at hb; cases hb
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih a]; simp [hnot]
      · have hin : inInt p s := (inIntB_eq_true_iff p s).mp hb
        simp only [↓reduceIte]
        constructor
        · intro he
          have hle := hgen ps (a + 1)
          rw [he] at hle
          exact absurd hle (Nat.not_succ_le_self a)
        · intro hall; exact absurd hin (hall p (List.mem_cons_self ..))
  have hone : ∀ (L : List (Nat × Nat)) (a : Nat),
      L.foldl (fun acc p => if inIntB p s then acc + 1 else acc) a = a + 1 ↔
      (∃ p ∈ L, inInt p s) ∧
      (∀ i j : Fin L.length, i ≠ j → inInt (L.get i) s → inInt (L.get j) s → False) := by
    intro L
    induction L with
    | nil => intro a; simp
    | cons p ps ih =>
      intro a; simp only [List.foldl_cons]
      cases hb : inIntB p s
      · have hnot : ¬ inInt p s := by
          intro h; have := (inIntB_eq_true_iff p s).mpr h; rw [this] at hb; cases hb
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih a]
        constructor
        · intro ⟨⟨q, hq, hqs⟩, hd⟩
          refine ⟨⟨q, List.mem_cons_of_mem p hq, hqs⟩, ?_⟩
          intro i j hne hi hj
          cases i using Fin.cases with
          | zero => simp at hi; exact hnot hi
          | succ i' =>
            cases j using Fin.cases with
            | zero => simp at hj; exact hnot hj
            | succ j' =>
              exact hd i' j' (fun he => hne (congrArg Fin.succ he)) (by simpa using hi) (by simpa using hj)
        · intro ⟨⟨q, hq, hqs⟩, hd⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact absurd hqs hnot
          · refine ⟨⟨q, hq', hqs⟩, ?_⟩
            intro i' j' hne hi hj
            exact hd i'.succ j'.succ (fun he => hne (Fin.succ_inj.mp he)) (by simpa using hi) (by simpa using hj)
      · have hin : inInt p s := (inIntB_eq_true_iff p s).mp hb
        simp only [↓reduceIte]
        rw [hzero_gen ps (a + 1)]
        constructor
        · intro hrest
          refine ⟨⟨p, List.mem_cons_self .., hin⟩, ?_⟩
          intro i j hne hi hj
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => exact hne rfl
            | succ j' => exact hrest (ps.get j') (List.get_mem _ _) (by simpa using hj)
          | succ i' => exact hrest (ps.get i') (List.get_mem _ _) (by simpa using hi)
        · intro ⟨_, hd⟩ q hq hqs
          have ⟨j', hj'⟩ := List.mem_iff_get.mp hq
          exact hd ⟨0, by simp⟩ j'.succ (by intro he; have := congrArg Fin.val he; simp at this)
            (by simpa using hin) (by change inInt (ps.get j') s; rw [hj']; exact hqs)
  simpa [countCov] using hone P 0

/-- Boolean check that `s` is an independent set of `P_m` (for `s < 2^m`). -/
def isIndepPathB (m s : Nat) : Bool :=
  (s < 2 ^ m) && ((s &&& (s >>> 1)) == 0)

theorem isIndepPathB_eq_true_iff (m s : Nat) :
    isIndepPathB m s = true ↔ isIndepPath m s := by
  unfold isIndepPathB isIndepPath
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine ⟨fun i hi => ?_, fun i ⟨h1, h2⟩ => ?_⟩
    · cases Nat.lt_or_ge i m with
      | inl hlt => exact hlt
      | inr hge =>
        have hfalse : s.testBit i = false := testBit_eq_false_of_lt
          (Nat.lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by omega) hge))
        rw [hfalse] at hi; cases hi
    · have ht := congrArg (fun x => x.testBit i) h.2
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit,
          Nat.add_comm 1 i, h1, h2] at ht
      cases ht
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · have hzero : ∀ i, i ≥ m → s.testBit i = false := fun i hi => isIndepPath_bound h hi
      clear h
      induction m generalizing s with
      | zero =>
        have : s = 0 := Nat.eq_of_testBit_eq (fun i => by rw [hzero i (Nat.zero_le i), Nat.zero_testBit])
        rw [this]; decide
      | succ m ih =>
        have hd : s / 2 < 2 ^ m := ih (s / 2) (fun i hi => by
          rw [show s / 2 = s >>> 1 by rw [Nat.shiftRight_eq_div_pow], Nat.testBit_shiftRight]
          exact hzero (1 + i) (by omega))
        have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
        omega
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
      cases h1 : s.testBit i
      · simp
      · cases h2 : s.testBit (i + 1)
        · simp
        · exact absurd ⟨h1, h2⟩ (h.2 i)

/-- Build an `ExactPartition m (fun s => isIndepPath m s ∧ s ≠ banned) d` from a kernel-checked list. -/
def checkBase (m banned d : Nat) (P : List (Nat × Nat)) : Bool :=
  P.all (fun p => isSubB p.1 p.2 && decide (popcount m p.2 ≥ d) &&
                  isIndepPathB m p.2 && !inIntB p banned) &&
  allBits m 0 (fun s =>
    let mem := isIndepPathB m s && (s != banned)
    if mem then countCov P s == 1 else countCov P s == 0)

def basePartOfCheck {m banned d : Nat} (P : List (Nat × Nat))
    (h : checkBase m banned d P = true) :
    ExactPartition m (fun s => isIndepPath m s ∧ s ≠ banned) d := by
  simp only [checkBase, Bool.and_eq_true] at h
  have hlist := List.all_eq_true.mp h.1
  have hall : ∀ s, s < 2 ^ m →
      (if isIndepPathB m s && (s != banned) then countCov P s == 1 else countCov P s == 0) = true := by
    intro s hs
    exact allBits_sound m 0
      (fun s => if isIndepPathB m s && (s != banned) then countCov P s == 1 else countCov P s == 0)
      (by simpa [Bool.and_eq_true] using h.2) s
      (fun i hi => by
        rw [Nat.zero_testBit]
        exact testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hi)))
      (fun _ _ => Nat.zero_testBit _)
  have hlt_of_mem : ∀ p ∈ P, ∀ s, inInt p s → s < 2 ^ m := by
    intro p hp s hs
    have hp_ok := hlist p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp_ok
    have hg : isIndepPath m p.2 := (isIndepPathB_eq_true_iff m p.2).mp hp_ok.1.2
    have hss : isIndepPath m s := isIndepPath_of_sub hs.2 hg
    have hb := (isIndepPathB_eq_true_iff m s).mpr hss
    unfold isIndepPathB at hb
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
  refine
    { intervals := P
      valid_sub := fun p hp => by
        have hp_ok := hlist p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp_ok
        exact (isSubB_eq_true_iff p.1 p.2).mp hp_ok.1.1.1
      valid_size := fun p hp => by
        have hp_ok := hlist p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp_ok
        exact hp_ok.1.1.2
      sound := fun p hp s hs => by
        have hp_ok := hlist p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp_ok
        have hg : isIndepPath m p.2 := (isIndepPathB_eq_true_iff m p.2).mp hp_ok.1.2
        have hss : isIndepPath m s := isIndepPath_of_sub hs.2 hg
        refine ⟨hss, ?_⟩
        intro heq
        have hb := hp_ok.2
        have ht := (inIntB_eq_true_iff p banned).mpr (heq ▸ hs)
        rw [ht] at hb; cases hb
      complete := fun s ⟨hs, hne⟩ => by
        have hlt : s < 2 ^ m := by
          have := (isIndepPathB_eq_true_iff m s).mpr hs
          unfold isIndepPathB at this
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp this).1
        have hok := hall s hlt
        have hmem : (isIndepPathB m s && (s != banned)) = true := by
          simp [(isIndepPathB_eq_true_iff m s).mpr hs, hne]
        rw [hmem] at hok
        exact ((countCov_eq_one_iff P s).mp (eq_of_beq hok)).1
      disjoint := fun i j hne s hsi hsj => by
        have hlt : s < 2 ^ m := hlt_of_mem (P.get i) (List.get_mem _ _) s hsi
        have hok := hall s hlt
        cases hmem : (isIndepPathB m s && (s != banned))
        · rw [hmem] at hok
          have hz := (countCov_eq_zero_iff P s).mp (eq_of_beq hok)
          exact hz (P.get i) (List.get_mem _ _) hsi
        · rw [hmem] at hok
          exact ((countCov_eq_one_iff P s).mp (eq_of_beq hok)).2 i j hne hsi hsj }

-- ============================================================================
-- Section 4: Explicit Minimal Base Cases A_3 (10 ints) and B_3 (11 ints)
-- ============================================================================

/-- 10-interval partition of `I(P_7) \ {A_3}` (`A_3 = {0, 3, 6}`, mask `73`) with depth 3. -/
def listA3 : List (Nat × Nat) :=
  [ (0,   84)   -- [] -> {2,4,6}
  , (1,   41)   -- [0] -> {0,3,5}
  , (2,   82)   -- [1] -> {1,4,6}
  , (8,   74)   -- [3] -> {1,3,6}
  , (32,  42)   -- [5] -> {1,3,5}
  , (5,   21)   -- [0,2] -> {0,2,4}
  , (17,  81)   -- [0,4] -> {0,4,6}
  , (36,  37)   -- [2,5] -> {0,2,5}
  , (65,  69)   -- [0,6] -> {0,2,6}
  , (85,  85)   -- [0,2,4,6] -> {0,2,4,6}
  ]

theorem check_listA3 : checkBase 7 73 3 listA3 = true := by decide

/-- Exact partition of `I(P_7) \ {A_3}` of depth `>= 3` (10 intervals, kernel-checked). -/
def partA3 : ExactPartition 7 (fun s => isIndepPath 7 s ∧ s ≠ maskA 3) 3 :=
  transportPart (basePartOfCheck listA3 check_listA3) (fun s => by
    have : maskA 3 = 73 := by decide
    simp [this])

/-- 11-interval partition of `I(P_9) \ {B_3}` (`B_3 = {1, 4, 7}`, mask `146`) with depth 4. -/
def listB3 : List (Nat × Nat) :=
  [ (0,   341)  -- [] -> {0,2,4,6,8}
  , (2,   298)  -- [1] -> {1,3,5,8}
  , (8,   169)  -- [3] -> {0,3,5,7}
  , (32,  165)  -- [5] -> {0,2,5,7}
  , (128, 149)  -- [7] -> {0,2,4,7}
  , (18,  338)  -- [1,4] -> {1,4,6,8}
  , (66,  330)  -- [1,6] -> {1,3,6,8}
  , (72,  329)  -- [3,6] -> {0,3,6,8}
  , (130, 170)  -- [1,7] -> {1,3,5,7}
  , (264, 297)  -- [3,8] -> {0,3,5,8}
  , (288, 293)  -- [5,8] -> {0,2,5,8}
  ]

theorem check_listB3 : checkBase 9 146 4 listB3 = true := by decide

/-- Exact partition of `I(P_9) \ {B_3}` of depth `>= 4` (11 intervals, kernel-checked). -/
def partB3 : ExactPartition 9 (fun s => isIndepPath 9 s ∧ s ≠ maskB 3) 4 :=
  transportPart (basePartOfCheck listB3 check_listB3) (fun s => by
    have : maskB 3 = 146 := by decide
    simp [this])

-- ============================================================================
-- Section 5: Stefan's Theorem (all m : Nat) via 3-Vertex Recursion
-- ============================================================================

/-- Checkable base cases `P_0, P_1, P_2, P_3`. -/
def listP0 : List (Nat × Nat) := [(0, 0)]
def listP1 : List (Nat × Nat) := [(0, 1)]
def listP2 : List (Nat × Nat) := [(0, 1), (2, 2)]
def listP3 : List (Nat × Nat) := [(0, 2), (1, 5), (4, 4)]

def checkPathBase (m d : Nat) (P : List (Nat × Nat)) : Bool :=
  P.all (fun p => isSubB p.1 p.2 && decide (popcount m p.2 ≥ d) && isIndepPathB m p.2) &&
  allBits m 0 (fun s => if isIndepPathB m s then countCov P s == 1 else countCov P s == 0)

def pathPartOfCheck {m d : Nat} (P : List (Nat × Nat)) (h : checkPathBase m d P = true) :
    ExactPartition m (isIndepPath m) d := by
  simp only [checkPathBase, Bool.and_eq_true] at h
  have hlist := List.all_eq_true.mp h.1
  have hall : ∀ s, s < 2 ^ m →
      (if isIndepPathB m s then countCov P s == 1 else countCov P s == 0) = true := by
    intro s hs
    exact allBits_sound m 0 _ h.2 s
      (fun i hi => by
        rw [Nat.zero_testBit]
        exact testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hi)))
      (fun _ _ => Nat.zero_testBit _)
  refine
    { intervals := P
      valid_sub := fun p hp => by
        have hp_ok := hlist p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_ok
        exact (isSubB_eq_true_iff p.1 p.2).mp hp_ok.1.1
      valid_size := fun p hp => by
        have hp_ok := hlist p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_ok
        exact hp_ok.1.2
      sound := fun p hp s hs => by
        have hp_ok := hlist p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_ok
        exact isIndepPath_of_sub hs.2 ((isIndepPathB_eq_true_iff m p.2).mp hp_ok.2)
      complete := fun s hs => by
        have hb := (isIndepPathB_eq_true_iff m s).mpr hs
        have hlt : s < 2 ^ m := of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
        have hok := hall s hlt; rw [hb] at hok
        exact ((countCov_eq_one_iff P s).mp (eq_of_beq hok)).1
      disjoint := fun i j hne s hsi hsj => by
        have hp_ok := hlist (P.get i) (List.get_mem _ _)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_ok
        have hss := isIndepPath_of_sub hsi.2 ((isIndepPathB_eq_true_iff m _).mp hp_ok.2)
        have hb := (isIndepPathB_eq_true_iff m s).mpr hss
        have hlt : s < 2 ^ m := of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
        have hok := hall s hlt; rw [hb] at hok
        exact ((countCov_eq_one_iff P s).mp (eq_of_beq hok)).2 i j hne hsi hsj }

theorem check_P0 : checkPathBase 0 0 listP0 = true := by decide
theorem check_P1 : checkPathBase 1 1 listP1 = true := by decide
theorem check_P2 : checkPathBase 2 1 listP2 = true := by decide
theorem check_P3 : checkPathBase 3 1 listP3 = true := by decide

/-- Helper: 3-vertex Stefan split for `I(P_m)` (`m >= 4`). -/
def stefanStep (m : Nat) (hm : 4 ≤ m)
    (P3 : ExactPartition (m - 3) (isIndepPath (m - 3)) ((m - 3 + 2) / 3))
    (P4 : ExactPartition (m - 4) (isIndepPath (m - 4)) ((m - 4 + 2) / 3)) :
    ExactPartition m (isIndepPath m) ((m + 2) / 3) := by
  let b3 := m - 3
  let b2 := m - 2
  let b1 := m - 1
  -- Case 1: s[b3] = 0, s[b1] = 0, s[b2] free -> addF = 0, addG = 1 <<< b2
  let C1 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit b3 = false ∧ s.testBit b1 = false) ((m + 2) / 3) :=
    liftPart 0 (1 <<< b2) (by omega) (fun _ h => by simp at h)
      (fun i hi => by rw [testBit_one_shiftLeft] at hi; have := of_decide_eq_true hi; omega)
      (fun _ hs i hi => isIndepPath_bound hs hi)
      (by rw [popcount_bit (by omega)]; omega)
      P3
      (fun s => by
        constructor
        · intro ⟨hs, h3, h1⟩
          refine ⟨fun _ h => by simp at h, fun i hi hsi => ?_, isIndepPath_trunc (by omega) hs⟩
          rw [testBit_one_shiftLeft]
          have hlt := hs.1 i hsi
          by_cases he : i = b2
          · simp [he]
          · exfalso
            by_cases h3e : i = b3
            · subst h3e; rw [h3] at hsi; cases hsi
            · by_cases h1e : i = b1
              · subst h1e; rw [h1] at hsi; cases hsi
              · omega
        · intro ⟨_, hG, hlow⟩
          have h3 : s.testBit b3 = false := by
            cases h : s.testBit b3
            · rfl
            · have := hG b3 (by omega) h; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega
          have h1 : s.testBit b1 = false := by
            cases h : s.testBit b1
            · rfl
            · have := hG b1 (by omega) h; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega
          refine ⟨isIndepPath_of_split (by omega) hlow
            (fun i hi hsi => by have := hG i hi hsi; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega)
            (fun i hi ⟨ha, hb⟩ => by
              have hia : i = b2 := testBit_one_shl_eq (hG i hi ha)
              have hib : i + 1 = b2 := testBit_one_shl_eq (hG (i + 1) (by omega) hb)
              omega)
            (Or.inr (fun ⟨_, ha⟩ => by rw [h3] at ha; cases ha)), h3, h1⟩)
  -- Case 2: s[b3] = 1, s[b2] = 0, s[b1] free -> addF = 1 <<< b3, addG = (1 <<< b3) ||| (1 <<< b1)
  let addG2 := (1 <<< b3) ||| (1 <<< b1)
  have hpop2 : popcount m addG2 = 2 := by
    rw [popcount_or_disjoint (fun i _ ⟨ha, hb⟩ => by
      rw [testBit_one_shiftLeft] at ha hb; have := of_decide_eq_true ha; have := of_decide_eq_true hb; omega)]
    rw [popcount_bit (by omega), popcount_bit (by omega)]
  let C2 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit b3 = true) ((m + 2) / 3) :=
    liftPart (1 <<< b3) addG2 (by omega)
      (fun i hi => by rw [Nat.testBit_or, hi]; rfl)
      (fun i hi => by
        rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at hi
        rcases Bool.or_eq_true_iff.mp hi with ha | hb
        · have := of_decide_eq_true ha; omega
        · have := of_decide_eq_true hb; omega)
      (fun _ hs i hi => isIndepPath_bound hs hi)
      (by rw [hpop2]; omega)
      P4
      (fun s => by
        constructor
        · intro ⟨hs, h3⟩
          refine ⟨fun i hi => by rw [testBit_one_shiftLeft] at hi; rw [of_decide_eq_true hi]; exact h3,
                  fun i hi hsi => ?_, isIndepPath_trunc (by omega) hs⟩
          rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
          have hlt := hs.1 i hsi
          by_cases h4e : i = m - 4
          · subst h4e; exact absurd ⟨hsi, by simpa [show m - 4 + 1 = b3 by omega] using h3⟩ (hs.2 (m - 4))
          · by_cases h2e : i = b2
            · subst h2e; exact absurd ⟨h3, by simpa [show b3 + 1 = b2 by omega] using hsi⟩ (hs.2 b3)
            · have : i = b3 ∨ i = b1 := by omega
              rcases this with rfl | rfl <;> simp
        · intro ⟨hF, hG, hlow⟩
          have h3 : s.testBit b3 = true := hF b3 (by rw [testBit_one_shiftLeft]; simp)
          have h4f : s.testBit (m - 4) = false := by
            cases h : s.testBit (m - 4)
            · rfl
            · have := hG (m - 4) (by omega) h
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at this
              have : m - 4 = b3 ∨ m - 4 = b1 := by simpa using this
              omega
          have h2f : s.testBit b2 = false := by
            cases h : s.testBit b2
            · rfl
            · have := hG b2 (by omega) h
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at this
              have : b2 = b3 ∨ b2 = b1 := by simpa using this
              omega
          refine ⟨isIndepPath_of_split (by omega) hlow
            (fun i hi hsi => by
              have := hG i hi hsi
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at this
              have : i = b3 ∨ i = b1 := by simpa using this
              omega)
            (fun i hi ⟨ha, hb⟩ => by
              have ha' := hG i hi ha
              have hb' := hG (i + 1) (by omega) hb
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at ha' hb'
              have hia : i = b3 ∨ i = b1 := by simpa using ha'
              have hib : i + 1 = b3 ∨ i + 1 = b1 := by simpa using hb'
              omega)
            (Or.inr (fun ⟨_, hb⟩ => by rw [h4f] at hb; cases hb)), h3⟩)
  -- Case 3: s[b3] = 0, s[b2] = 0, s[b1] = 1 -> addF = 1 <<< b1, addG = 1 <<< b1
  let C3 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit b3 = false ∧ s.testBit b1 = true) ((m + 2) / 3) :=
    liftPart (1 <<< b1) (1 <<< b1) (by omega) (fun _ h => h)
      (fun i hi => by rw [testBit_one_shiftLeft] at hi; have := of_decide_eq_true hi; omega)
      (fun _ hs i hi => isIndepPath_bound hs hi)
      (by rw [popcount_bit (by omega)]; omega)
      P3
      (fun s => by
        constructor
        · intro ⟨hs, h3, h1⟩
          refine ⟨fun i hi => by rw [testBit_one_shiftLeft] at hi; rw [of_decide_eq_true hi]; exact h1,
                  fun i hi hsi => ?_, isIndepPath_trunc (by omega) hs⟩
          rw [testBit_one_shiftLeft]
          have hlt := hs.1 i hsi
          by_cases h3e : i = b3
          · subst h3e; rw [h3] at hsi; cases hsi
          · by_cases h2e : i = b2
            · subst h2e; exact absurd ⟨hsi, by simpa [show b2 + 1 = b1 by omega] using h1⟩ (hs.2 b2)
            · have : i = b1 := by omega
              subst this; simp
        · intro ⟨hF, hG, hlow⟩
          have h1 : s.testBit b1 = true := hF b1 (by rw [testBit_one_shiftLeft]; simp)
          have h3 : s.testBit b3 = false := by
            cases h : s.testBit b3
            · rfl
            · have := hG b3 (by omega) h; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega
          refine ⟨isIndepPath_of_split (by omega) hlow
            (fun i hi hsi => by have := hG i hi hsi; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega)
            (fun i hi ⟨ha, hb⟩ => by
              have hia : i = b1 := testBit_one_shl_eq (hG i hi ha)
              have hib : i + 1 = b1 := testBit_one_shl_eq (hG (i + 1) (by omega) hb)
              omega)
            (Or.inr (fun ⟨_, ha⟩ => by rw [h3] at ha; cases ha)), h3, h1⟩)
  let C13 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit b3 = false) ((m + 2) / 3) :=
    unionPart C1 C3 (Nat.le_refl _) (Nat.le_refl _)
      (fun s h1 h3 => by rw [h1.2.2] at h3; cases h3.2.2)
      (fun s => by
        constructor
        · intro ⟨hs, h3⟩; cases h1 : s.testBit b1
          · exact Or.inl ⟨hs, h3, rfl⟩
          · exact Or.inr ⟨hs, h3, rfl⟩
        · intro h; rcases h with ⟨hs, h3, _⟩ | ⟨hs, h3, _⟩ <;> exact ⟨hs, h3⟩)
  exact unionPart C13 C2 (Nat.le_refl _) (Nat.le_refl _)
    (fun s h13 h2 => by rw [h13.2] at h2; cases h2.2)
    (fun s => by
      cases h3 : s.testBit b3 <;> simp)

/-- Stefan's Theorem: for every `m : Nat`, `I(P_m)` admits an exact Boolean interval partition
    with minimum upper-endpoint cardinality `>= (m + 2) / 3 = ceil(m / 3)`. -/
def stefanPath (m : Nat) : ExactPartition m (isIndepPath m) ((m + 2) / 3) :=
  match m with
  | 0 => pathPartOfCheck listP0 check_P0
  | 1 => pathPartOfCheck listP1 check_P1
  | 2 => pathPartOfCheck listP2 check_P2
  | 3 => pathPartOfCheck listP3 check_P3
  | m + 4 => stefanStep (m + 4) (by omega) (stefanPath (m + 1)) (stefanPath m)

-- ============================================================================
-- Section 6: Theorem A: I(P_{3k-2}) \ {A_k} has exact partition depth = k (k >= 3)
-- ============================================================================

/-- Helper: inductive step `k-1 -> k` for Theorem A (`k >= 4`). -/
def theoremAStep (k : Nat) (hk : 4 ≤ k)
    (PA : ExactPartition (3 * (k - 1) - 2) (fun s => isIndepPath (3 * (k - 1) - 2) s ∧ s ≠ maskA (k - 1)) (k - 1)) :
    ExactPartition (3 * k - 2) (fun s => isIndepPath (3 * k - 2) s ∧ s ≠ maskA k) k := by
  let m := 3 * k - 2
  have hm3 : m - 3 = 3 * (k - 1) - 2 := by omega
  have hm4 : m - 4 = 3 * k - 6 := by omega
  have hboundA : ∀ s, (isIndepPath (m - 3) s ∧ s ≠ maskA (k - 1)) → ∀ i, i ≥ m - 3 → s.testBit i = false :=
    fun _ hs i hi => isIndepPath_bound hs.1 hi
  let P3 := stefanPath (m - 3)
  let P4 := stefanPath (m - 4)
  let PA' : ExactPartition (m - 3) (fun s => isIndepPath (m - 3) s ∧ s ≠ maskA (k - 1)) (k - 1) := by
    rw [hm3]; exact PA
  -- Case 1: s[m-3] = 0, s[m-1] = 0, s[m-2] free (never equals maskA k since maskA k has bit m-1 = 1!)
  let C1 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit (m - 3) = false ∧ s.testBit (m - 1) = false) k :=
    liftPart 0 (1 <<< (m - 2)) (by omega) (fun _ h => by simp at h)
      (fun i hi => by rw [testBit_one_shiftLeft] at hi; have := of_decide_eq_true hi; omega)
      (fun _ hs i hi => isIndepPath_bound hs hi)
      (by rw [popcount_bit (by omega)]; omega)
      P3
      (fun s => by
        constructor
        · intro ⟨hs, h3, h1⟩
          refine ⟨fun _ h => by simp at h, fun i hi hsi => ?_, isIndepPath_trunc (by omega) hs⟩
          rw [testBit_one_shiftLeft]
          have hlt := hs.1 i hsi
          by_cases h3e : i = m - 3
          · subst h3e; rw [h3] at hsi; cases hsi
          · by_cases h1e : i = m - 1
            · subst h1e; rw [h1] at hsi; cases hsi
            · have : i = m - 2 := by omega
              subst this; simp
        · intro ⟨_, hG, hlow⟩
          have h3 : s.testBit (m - 3) = false := by
            cases h : s.testBit (m - 3)
            · rfl
            · have := hG (m - 3) (by omega) h; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega
          have h1 : s.testBit (m - 1) = false := by
            cases h : s.testBit (m - 1)
            · rfl
            · have := hG (m - 1) (by omega) h; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega
          refine ⟨isIndepPath_of_split (by omega) hlow
            (fun i hi hsi => by have := hG i hi hsi; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega)
            (fun i hi ⟨ha, hb⟩ => by
              have hia : i = m - 2 := testBit_one_shl_eq (hG i hi ha)
              have hib : i + 1 = m - 2 := testBit_one_shl_eq (hG (i + 1) (by omega) hb)
              omega)
            (Or.inr (fun ⟨_, ha⟩ => by rw [h3] at ha; cases ha)), h3, h1⟩)
  -- Case 2: s[m-3] = 1, s[m-2] = 0, s[m-1] free (never equals maskA k since maskA k has bit m-3 = 0!)
  let addG2 := (1 <<< (m - 3)) ||| (1 <<< (m - 1))
  have hpop2 : popcount m addG2 = 2 := by
    rw [popcount_or_disjoint (fun i _ ⟨ha, hb⟩ => by
      rw [testBit_one_shiftLeft] at ha hb; have := of_decide_eq_true ha; have := of_decide_eq_true hb; omega)]
    rw [popcount_bit (by omega), popcount_bit (by omega)]
  let C2 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit (m - 3) = true) k :=
    liftPart (1 <<< (m - 3)) addG2 (by omega)
      (fun i hi => by rw [Nat.testBit_or, hi]; rfl)
      (fun i hi => by
        rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at hi
        rcases Bool.or_eq_true_iff.mp hi with ha | hb
        · have := of_decide_eq_true ha; omega
        · have := of_decide_eq_true hb; omega)
      (fun _ hs i hi => isIndepPath_bound hs hi)
      (by rw [hpop2]; omega)
      P4
      (fun s => by
        constructor
        · intro ⟨hs, h3⟩
          refine ⟨fun i hi => by rw [testBit_one_shiftLeft] at hi; rw [of_decide_eq_true hi]; exact h3,
                  fun i hi hsi => ?_, isIndepPath_trunc (by omega) hs⟩
          rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
          have hlt := hs.1 i hsi
          by_cases h4e : i = m - 4
          · subst h4e; exact absurd ⟨hsi, by simpa [show m - 4 + 1 = m - 3 by omega] using h3⟩ (hs.2 (m - 4))
          · by_cases h2e : i = m - 2
            · subst h2e; exact absurd ⟨h3, by simpa [show m - 3 + 1 = m - 2 by omega] using hsi⟩ (hs.2 (m - 3))
            · have : i = m - 3 ∨ i = m - 1 := by omega
              rcases this with rfl | rfl <;> simp
        · intro ⟨hF, hG, hlow⟩
          have h3 : s.testBit (m - 3) = true := hF (m - 3) (by rw [testBit_one_shiftLeft]; simp)
          have h4f : s.testBit (m - 4) = false := by
            cases h : s.testBit (m - 4)
            · rfl
            · have := hG (m - 4) (by omega) h
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at this
              have : m - 4 = m - 3 ∨ m - 4 = m - 1 := by simpa using this
              omega
          refine ⟨isIndepPath_of_split (by omega) hlow
            (fun i hi hsi => by
              have := hG i hi hsi
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at this
              have : i = m - 3 ∨ i = m - 1 := by simpa using this
              omega)
            (fun i hi ⟨ha, hb⟩ => by
              have ha' := hG i hi ha
              have hb' := hG (i + 1) (by omega) hb
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at ha' hb'
              have hia : i = m - 3 ∨ i = m - 1 := by simpa using ha'
              have hib : i + 1 = m - 3 ∨ i + 1 = m - 1 := by simpa using hb'
              omega)
            (Or.inr (fun ⟨_, hb⟩ => by rw [h4f] at hb; cases hb)), h3⟩)
  -- Case 3: s[m-3] = 0, s[m-2] = 0, s[m-1] = 1, s ≠ maskA k <-> truncBits (m-3) s ≠ maskA (k-1)
  let C3 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit (m - 3) = false ∧ s.testBit (m - 1) = true ∧ s ≠ maskA k) k :=
    liftPart (1 <<< (m - 1)) (1 <<< (m - 1)) (by omega) (fun _ h => h)
      (fun i hi => by rw [testBit_one_shiftLeft] at hi; have := of_decide_eq_true hi; omega)
      hboundA
      (by rw [popcount_bit (by omega)]; omega)
      PA'
      (fun s => by
        constructor
        · intro ⟨hs, h3, h1, hne⟩
          refine ⟨fun i hi => by rw [testBit_one_shiftLeft] at hi; rw [of_decide_eq_true hi]; exact h1,
                  fun i hi hsi => ?_, isIndepPath_trunc (by omega) hs, ?_⟩
          · rw [testBit_one_shiftLeft]
            have hlt := hs.1 i hsi
            by_cases h3e : i = m - 3
            · subst h3e; rw [h3] at hsi; cases hsi
            · by_cases h2e : i = m - 2
              · subst h2e; exact absurd ⟨hsi, by simpa [show m - 2 + 1 = m - 1 by omega] using h1⟩ (hs.2 (m - 2))
              · have : i = m - 1 := by omega
                subst this; simp
          · intro htr
            apply hne
            apply Nat.eq_of_testBit_eq
            intro i
            by_cases hlt : i < m - 3
            · have := congrArg (fun x => x.testBit i) htr
              rw [testBit_truncBits] at this; simp [hlt] at this
              rw [this, testBit_maskA, testBit_maskA]
              have : i < 3 * (k - 1) ↔ i < 3 * k := by omega
              simp [this]
            · rw [testBit_maskA]
              by_cases h3e : i = m - 3
              · subst h3e; rw [h3]; simp; omega
              · by_cases h2e : i = m - 2
                · subst h2e
                  have h2f : s.testBit (m - 2) = false := by
                    cases h : s.testBit (m - 2)
                    · rfl
                    · exact absurd ⟨h, by simpa [show m - 2 + 1 = m - 1 by omega] using h1⟩ (hs.2 (m - 2))
                  rw [h2f]; simp; omega
                · by_cases h1e : i = m - 1
                  · subst h1e; rw [h1]; simp; omega
                  · rw [isIndepPath_bound hs (by omega)]; simp; omega
        · intro ⟨hF, hG, hlow, hne_tr⟩
          have h1 : s.testBit (m - 1) = true := hF (m - 1) (by rw [testBit_one_shiftLeft]; simp)
          have h3 : s.testBit (m - 3) = false := by
            cases h : s.testBit (m - 3)
            · rfl
            · have := hG (m - 3) (by omega) h; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega
          refine ⟨isIndepPath_of_split (by omega) hlow
            (fun i hi hsi => by have := hG i hi hsi; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega)
            (fun i hi ⟨ha, hb⟩ => by
              have hia : i = m - 1 := testBit_one_shl_eq (hG i hi ha)
              have hib : i + 1 = m - 1 := testBit_one_shl_eq (hG (i + 1) (by omega) hb)
              omega)
            (Or.inr (fun ⟨_, ha⟩ => by rw [h3] at ha; cases ha)), h3, h1, ?_⟩
          intro heq; subst heq
          apply hne_tr
          apply Nat.eq_of_testBit_eq
          intro i
          rw [testBit_truncBits, testBit_maskA, testBit_maskA]
          by_cases hlt : i < m - 3
          · simp [hlt]
            have hiff : i < 3 * k ↔ i < 3 * (k - 1) := by omega
            simp [hiff]
          · simp [hlt]; intro ha hb; omega)
  let C13 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit (m - 3) = false ∧ s ≠ maskA k) k :=
    unionPart C1 C3 (Nat.le_refl _) (Nat.le_refl _)
      (fun s h1 h3 => by rw [h1.2.2] at h3; cases h3.2.2.1)
      (fun s => by
        constructor
        · intro ⟨hs, h3, hne⟩
          cases h1 : s.testBit (m - 1)
          · exact Or.inl ⟨hs, h3, rfl⟩
          · exact Or.inr ⟨hs, h3, rfl, hne⟩
        · intro h
          rcases h with ⟨hs, h3, h1⟩ | ⟨hs, h3, _, hne⟩
          · refine ⟨hs, h3, ?_⟩
            intro heq; subst heq
            rw [testBit_maskA] at h1
            have : m - 1 < 3 * k ∧ (m - 1) % 3 = 0 := by omega
            simp [this] at h1
          · exact ⟨hs, h3, hne⟩)
  exact unionPart C13 C2 (Nat.le_refl _) (Nat.le_refl _)
    (fun s h13 h2 => by rw [h13.2.1] at h2; cases h2.2)
    (fun s => by
      constructor
      · intro ⟨hs, hne⟩
        cases h3 : s.testBit (m - 3)
        · exact Or.inl ⟨hs, rfl, hne⟩
        · exact Or.inr ⟨hs, rfl⟩
      · intro h
        rcases h with ⟨hs, _, hne⟩ | ⟨hs, h3⟩
        · exact ⟨hs, hne⟩
        · refine ⟨hs, ?_⟩
          intro heq; subst heq
          rw [testBit_maskA] at h3
          have := of_decide_eq_true h3
          omega)

/-- Theorem A (Lower Bound): for every `k >= 3`, `I(P_{3k-2}) \ {A_k}` admits an exact Boolean
    interval partition with minimum upper-endpoint cardinality `>= k`. -/
def theoremA : (k : Nat) → 3 ≤ k →
    ExactPartition (3 * k - 2) (fun s => isIndepPath (3 * k - 2) s ∧ s ≠ maskA k) k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => partA3
  | k + 4, _ => theoremAStep (k + 4) (by omega) (theoremA (k + 3) (by omega))

-- ============================================================================
-- Section 7: Theorem B: I(P_{3k}) \ {B_k} has exact partition depth = k+1 (k >= 3)
-- ============================================================================

/-- Helper: exact partition of `I(P_{3k-4}) \ {B_{k-1}}` of depth `>= k-1` (for `k >= 4`). -/
def partMidB (k : Nat) (hk : 4 ≤ k) :
    ExactPartition (3 * k - 4) (fun s => isIndepPath (3 * k - 4) s ∧ s ≠ maskB (k - 1)) (k - 1) := by
  let mm := 3 * k - 4
  have hlen1 : 3 * (k - 1) - 2 + 1 = mm := by omega
  -- Case 0: s[0] = 0 -> shift1(theoremA (k-1))
  let M0_raw : ExactPartition (3 * (k - 1) - 2 + 1)
      (fun s => (∀ i, i < 1 → s.testBit i = false) ∧
                (isIndepPath (3 * (k - 1) - 2) (s >>> 1) ∧ s >>> 1 ≠ maskA (k - 1))) (k - 1) :=
    shiftPart 1 (theoremA (k - 1) (by omega)) (fun _ => Iff.rfl)
  let M0 : ExactPartition mm (fun s => isIndepPath mm s ∧ s ≠ maskB (k - 1) ∧ s.testBit 0 = false) (k - 1) := by
    rw [hlen1] at M0_raw
    exact transportPart M0_raw (fun s => by
      constructor
      · intro ⟨hlow, hsr, hneA⟩
        have h0 : s.testBit 0 = false := hlow 0 (by omega)
        have hpath : isIndepPath mm s := by
          constructor
          · intro i hi
            by_cases h0i : i = 0
            · subst h0i; rw [h0] at hi; cases hi
            · have := hsr.1 (i - 1) (by rw [Nat.testBit_shiftRight, show 1 + (i - 1) = i by omega]; exact hi)
              omega
          · intro i ⟨ha, hb⟩
            by_cases h0i : i = 0
            · subst h0i; rw [h0] at ha; cases ha
            · apply hsr.2 (i - 1)
              rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
                  show 1 + (i - 1) = i by omega, show 1 + (i - 1 + 1) = i + 1 by omega]
              exact ⟨ha, hb⟩
        refine ⟨hpath, ?_, h0⟩
        intro heq; subst heq
        apply hneA; exact maskB_shiftRight1 (k - 1)
      · intro ⟨hs, hneB, h0⟩
        refine ⟨fun i hi => by
                  have hiz : i = 0 := by omega
                  rw [hiz]; exact h0,
                isIndepPath_shiftRight (by simpa [show 3 * (k - 1) - 2 + 1 = mm by omega] using hs), ?_⟩
        intro heq
        apply hneB
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases h0i : i = 0
        · subst h0i; rw [h0, testBit_maskB]; simp
        · have ht := congrArg (fun x => x.testBit (i - 1)) heq
          rw [Nat.testBit_shiftRight, show 1 + (i - 1) = i by omega, testBit_maskA] at ht
          rw [ht, testBit_maskB]
          by_cases hcond : i - 1 < 3 * (k - 1) ∧ (i - 1) % 3 = 0
          · have : i < 3 * (k - 1) ∧ i % 3 = 1 := by omega
            simp [hcond, this]
          · have : ¬ (i < 3 * (k - 1) ∧ i % 3 = 1) := by omega
            simp [hcond, this])
  -- Case 1: s[0] = 1, s[1] = 0 -> shift2(stefanPath (3k-6)) lifted by fixing bit 0!
  let len2 := 3 * k - 6
  let M1 : ExactPartition mm (fun s => isIndepPath mm s ∧ s.testBit 0 = true) (k - 1) :=
    { intervals := liftList 1 1 (shiftList 2 (stefanPath len2).intervals)
      valid_sub := fun q hq => by
        rcases mem_liftList_iff.mp hq with ⟨p, hp, rfl⟩
        rcases mem_shiftList_iff.mp hp with ⟨r, hr, rfl⟩
        exact isSub_or (isSub_shiftLeft ((stefanPath len2).valid_sub r hr)) (fun _ h => h)
      valid_size := fun q hq => by
        rcases mem_liftList_iff.mp hq with ⟨p, hp, rfl⟩
        rcases mem_shiftList_iff.mp hp with ⟨r, hr, rfl⟩
        have hdisj : ∀ i, i < mm → ¬ ((r.2 <<< 2).testBit i = true ∧ (1 : Nat).testBit i = true) := by
          intro i _ ⟨h1, h2⟩
          rw [Nat.testBit_shiftLeft] at h1
          have : i = 0 := by
            rw [show (1 : Nat) = 1 <<< 0 by rfl, testBit_one_shiftLeft] at h2
            exact of_decide_eq_true h2
          subst this; simp at h1
        rw [popcount_or_disjoint hdisj, show mm = len2 + 2 by omega, popcount_shiftLeft_add,
            show (1 : Nat) = 1 <<< 0 by rfl, popcount_bit (by omega)]
        have hv := (stefanPath len2).valid_size r hr
        omega
      sound := fun q hq s hs => by
        rcases mem_liftList_iff.mp hq with ⟨p, hp, rfl⟩
        rcases mem_shiftList_iff.mp hp with ⟨r, hr, rfl⟩
        have h0 : s.testBit 0 = true := hs.1 0 (by rw [Nat.testBit_or]; simp)
        have h1 : s.testBit 1 = false := by
          cases hb : s.testBit 1
          · rfl
          · have := hs.2 1 hb
            rw [Nat.testBit_or, Nat.testBit_shiftLeft] at this
            simp [show (1 : Nat).testBit 1 = false by decide] at this
        have hsr : isIndepPath len2 (s >>> 2) := (stefanPath len2).sound r hr (s >>> 2) ⟨fun i hi => by
          rw [Nat.testBit_shiftRight]
          apply hs.1 (2 + i)
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          simp [show 2 + i ≥ 2 by omega, show 2 + i - 2 = i by omega, hi], fun i hi => by
          rw [Nat.testBit_shiftRight] at hi
          have ht := hs.2 (2 + i) hi
          rw [Nat.testBit_or, Nat.testBit_shiftLeft] at ht
          have hne0 : (1 : Nat).testBit (2 + i) = false := by
            rw [show (1 : Nat) = 1 <<< 0 by rfl, testBit_one_shiftLeft]; simp
          rw [hne0, Bool.or_false] at ht
          simp [show 2 + i ≥ 2 by omega, show 2 + i - 2 = i by omega] at ht
          exact ht⟩
        refine ⟨⟨fun i hi => ?_, fun i ⟨ha, hb⟩ => ?_⟩, h0⟩
        · by_cases hlt : i < 2
          · omega
          · have := hsr.1 (i - 2) (by rw [Nat.testBit_shiftRight, show 2 + (i - 2) = i by omega]; exact hi)
            omega
        · by_cases h0i : i = 0
          · subst h0i; rw [h1] at hb; cases hb
          · by_cases h1i : i = 1
            · subst h1i; rw [h1] at ha; cases ha
            · apply hsr.2 (i - 2)
              rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
                  show 2 + (i - 2) = i by omega, show 2 + (i - 2 + 1) = i + 1 by omega]
              exact ⟨ha, hb⟩
      complete := fun s ⟨hs, h0⟩ => by
        have h1 : s.testBit 1 = false := by
          cases hb : s.testBit 1
          · rfl
          · exact absurd ⟨h0, hb⟩ (hs.2 0)
        have hsr : isIndepPath len2 (s >>> 2) := isIndepPath_shiftRight (by simpa [show len2 + 2 = mm by omega] using hs)
        rcases (stefanPath len2).complete (s >>> 2) hsr with ⟨r, hr, hrr⟩
        refine ⟨(r.1 <<< 2 ||| 1, r.2 <<< 2 ||| 1),
                mem_liftList_iff.mpr ⟨(r.1 <<< 2, r.2 <<< 2), mem_shiftList_iff.mpr ⟨r, hr, rfl⟩, rfl⟩,
                ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
        · rw [Nat.testBit_or] at hi
          rcases Bool.or_eq_true_iff.mp hi with ha | hb
          · rw [Nat.testBit_shiftLeft] at ha
            by_cases hge : i ≥ 2
            · simp [hge] at ha
              have := hrr.1 (i - 2) ha
              rw [Nat.testBit_shiftRight, show 2 + (i - 2) = i by omega] at this; exact this
            · simp [hge] at ha
          · have : i = 0 := by
              rw [show (1 : Nat) = 1 <<< 0 by rfl, testBit_one_shiftLeft] at hb
              exact of_decide_eq_true hb
            subst this; exact h0
        · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases h0i : i = 0
          · subst h0i; simp
          · by_cases h1i : i = 1
            · subst h1i; rw [h1] at hi; cases hi
            · apply Bool.or_eq_true_iff.mpr; left
              simp [show i ≥ 2 by omega]
              apply hrr.2 (i - 2)
              rw [Nat.testBit_shiftRight, show 2 + (i - 2) = i by omega]; exact hi
      disjoint := fun i j hne s hsi hsj => by
        let P0 := stefanPath len2
        have hi' : i.val < P0.intervals.length := by simpa [liftList, shiftList] using i.isLt
        have hj' : j.val < P0.intervals.length := by simpa [liftList, shiftList] using j.isLt
        have hgi : (liftList 1 1 (shiftList 2 P0.intervals)).get i =
            ((P0.intervals.get ⟨i.val, hi'⟩).1 <<< 2 ||| 1, (P0.intervals.get ⟨i.val, hi'⟩).2 <<< 2 ||| 1) := by
          have h1 : (liftList 1 1 (shiftList 2 P0.intervals)).get i =
              (((shiftList 2 P0.intervals).get ⟨i.val, by simpa [shiftList] using hi'⟩).1 ||| 1,
               ((shiftList 2 P0.intervals).get ⟨i.val, by simpa [shiftList] using hi'⟩).2 ||| 1) :=
            fin_get_map (fun p : Nat × Nat => (p.1 ||| 1, p.2 ||| 1)) (shiftList 2 P0.intervals) i
              (by simpa [shiftList] using hi')
          have h2 : (shiftList 2 P0.intervals).get ⟨i.val, by simpa [shiftList] using hi'⟩ =
              ((P0.intervals.get ⟨i.val, hi'⟩).1 <<< 2, (P0.intervals.get ⟨i.val, hi'⟩).2 <<< 2) :=
            fin_get_map (fun p : Nat × Nat => (p.1 <<< 2, p.2 <<< 2)) P0.intervals
              ⟨i.val, by simpa [shiftList] using hi'⟩ hi'
          rw [h1, h2]
        have hgj : (liftList 1 1 (shiftList 2 P0.intervals)).get j =
            ((P0.intervals.get ⟨j.val, hj'⟩).1 <<< 2 ||| 1, (P0.intervals.get ⟨j.val, hj'⟩).2 <<< 2 ||| 1) := by
          have h1 : (liftList 1 1 (shiftList 2 P0.intervals)).get j =
              (((shiftList 2 P0.intervals).get ⟨j.val, by simpa [shiftList] using hj'⟩).1 ||| 1,
               ((shiftList 2 P0.intervals).get ⟨j.val, by simpa [shiftList] using hj'⟩).2 ||| 1) :=
            fin_get_map (fun p : Nat × Nat => (p.1 ||| 1, p.2 ||| 1)) (shiftList 2 P0.intervals) j
              (by simpa [shiftList] using hj')
          have h2 : (shiftList 2 P0.intervals).get ⟨j.val, by simpa [shiftList] using hj'⟩ =
              ((P0.intervals.get ⟨j.val, hj'⟩).1 <<< 2, (P0.intervals.get ⟨j.val, hj'⟩).2 <<< 2) :=
            fin_get_map (fun p : Nat × Nat => (p.1 <<< 2, p.2 <<< 2)) P0.intervals
              ⟨j.val, by simpa [shiftList] using hj'⟩ hj'
          rw [h1, h2]
        rw [hgi] at hsi; rw [hgj] at hsj
        have hto : ∀ r : Nat × Nat, inInt (r.1 <<< 2 ||| 1, r.2 <<< 2 ||| 1) s → inInt r (s >>> 2) := by
          intro r hsr
          refine ⟨fun t ht => ?_, fun t ht => ?_⟩
          · rw [Nat.testBit_shiftRight]
            apply hsr.1 (2 + t)
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            simp [show 2 + t ≥ 2 by omega, show 2 + t - 2 = t by omega, ht]
          · rw [Nat.testBit_shiftRight] at ht
            have h := hsr.2 (2 + t) ht
            rw [Nat.testBit_or, Nat.testBit_shiftLeft] at h
            have hne0 : (1 : Nat).testBit (2 + t) = false := by
              rw [show (1 : Nat) = 1 <<< 0 by rfl, testBit_one_shiftLeft]; simp
            rw [hne0, Bool.or_false] at h
            simp [show 2 + t ≥ 2 by omega, show 2 + t - 2 = t by omega] at h
            exact h
        exact P0.disjoint ⟨i.val, hi'⟩ ⟨j.val, hj'⟩
          (fun heq => hne (Fin.ext (by have hv : (⟨i.val, hi'⟩ : Fin P0.intervals.length).val = (⟨j.val, hj'⟩ : Fin P0.intervals.length).val := congrArg Fin.val heq; exact hv)))
          (s >>> 2) (hto _ hsi) (hto _ hsj) }
  exact unionPart M0 M1 (Nat.le_refl _) (Nat.le_refl _)
    (fun s h0 h1 => by rw [h0.2.2] at h1; cases h1.2)
    (fun s => by
      constructor
      · intro ⟨hs, hneB⟩
        cases h0 : s.testBit 0
        · exact Or.inl ⟨hs, hneB, rfl⟩
        · exact Or.inr ⟨hs, rfl⟩
      · intro h
        rcases h with ⟨hs, hneB, _⟩ | ⟨hs, h0⟩
        · exact ⟨hs, hneB⟩
        · refine ⟨hs, ?_⟩
          intro heq; subst heq
          rw [testBit_maskB] at h0; simp at h0)

/-- Helper: inductive step `k-1 -> k` for Theorem B (`k >= 4`). -/
def theoremBStep (k : Nat) (hk : 4 ≤ k)
    (PB : ExactPartition (3 * (k - 1)) (fun s => isIndepPath (3 * (k - 1)) s ∧ s ≠ maskB (k - 1)) k) :
    ExactPartition (3 * k) (fun s => isIndepPath (3 * k) s ∧ s ≠ maskB k) (k + 1) := by
  let m := 3 * k
  let b3 := m - 3
  let b2 := m - 2
  let b1 := m - 1
  have hm3 : m - 3 = 3 * (k - 1) := by omega
  have hm4 : m - 4 = 3 * k - 4 := by omega
  let PB' : ExactPartition (m - 3) (fun s => isIndepPath (m - 3) s ∧ s ≠ maskB (k - 1)) k := by
    rw [hm3]; exact PB
  let Pmid : ExactPartition (m - 4) (fun s => isIndepPath (m - 4) s ∧ s ≠ maskB (k - 1)) (k - 1) := by
    rw [hm4]; exact partMidB k hk
  have hB_bound : ∀ s, (isIndepPath (m - 3) s ∧ s ≠ maskB (k - 1)) → ∀ i, i ≥ m - 3 → s.testBit i = false :=
    fun _ hs i hi => isIndepPath_bound hs.1 hi
  have hM_bound : ∀ s, (isIndepPath (m - 4) s ∧ s ≠ maskB (k - 1)) → ∀ i, i ≥ m - 4 → s.testBit i = false :=
    fun _ hs i hi => isIndepPath_bound hs.1 hi
  -- Piece 0: special 2-cube [maskB (k-1), maskB (k-1) ||| (1 <<< b3) ||| (1 <<< b1)]
  let g0 := maskB (k - 1) ||| ((1 <<< b3) ||| (1 <<< b1))
  have hpop0 : popcount m g0 = k + 1 := by
    have hdisj1 : ∀ i, i < m → ¬ ((1 <<< b3).testBit i = true ∧ (1 <<< b1).testBit i = true) := by
      intro i _ ⟨ha, hb⟩; rw [testBit_one_shiftLeft] at ha hb
      have := of_decide_eq_true ha; have := of_decide_eq_true hb; omega
    have hdisj2 : ∀ i, i < m → ¬ ((maskB (k - 1)).testBit i = true ∧ ((1 <<< b3) ||| (1 <<< b1)).testBit i = true) := by
      intro i _ ⟨ha, hb⟩
      rw [testBit_maskB] at ha; have := (of_decide_eq_true ha).1
      rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at hb
      have : i = b3 ∨ i = b1 := by simpa using hb
      omega
    rw [popcount_or_disjoint hdisj2, popcount_or_disjoint hdisj1,
        popcount_bit (by omega), popcount_bit (by omega),
        popcount_eq_of_le_bound (by omega : 3 * (k - 1) ≤ m) (fun i hi => by
          rw [testBit_maskB]; simp [show ¬(i < 3 * (k - 1)) by omega]),
        popcount_maskB]
    omega
  let C0 : ExactPartition m (fun s => isIndepPath m s ∧ s ≠ maskB k ∧ truncBits (m - 3) s = maskB (k - 1)) (k + 1) :=
    singletonIntPart (maskB (k - 1)) g0
      (fun i hi => by rw [Nat.testBit_or, hi]; rfl)
      (by rw [hpop0]; exact Nat.le_refl _)
      (fun s => by
        constructor
        · intro ⟨hs, hneB, htr⟩
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · have hlt : i < m - 3 := by rw [testBit_maskB] at hi; have := (of_decide_eq_true hi).1; omega
            have := congrArg (fun x => x.testBit i) htr
            rw [testBit_truncBits] at this; simp [hlt] at this; rw [this, hi]
          · rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
            by_cases hlt : i < m - 3
            · apply Bool.or_eq_true_iff.mpr; left
              have := congrArg (fun x => x.testBit i) htr
              rw [testBit_truncBits] at this; simp [hlt] at this; rw [← this, hi]
            · have hltm := hs.1 i hi
              by_cases h2e : i = b2
              · subst h2e
                exfalso; apply hneB; apply Nat.eq_of_testBit_eq; intro j
                by_cases hjl : j < m - 3
                · have := congrArg (fun x => x.testBit j) htr
                  rw [testBit_truncBits] at this; simp [hjl] at this
                  rw [this, testBit_maskB, testBit_maskB]
                  have : j < 3 * (k - 1) ↔ j < 3 * k := by omega
                  simp [this]
                · rw [testBit_maskB]
                  by_cases hj3 : j = b3
                  · subst hj3
                    have : s.testBit b3 = false := by
                      cases h : s.testBit b3
                      · rfl
                      · exact absurd ⟨h, by simpa [show b3 + 1 = b2 by omega] using hi⟩ (hs.2 b3)
                    rw [this]; simp; omega
                  · by_cases hj2 : j = b2
                    · subst hj2; rw [hi]; simp; omega
                    · by_cases hj1 : j = b1
                      · subst hj1
                        have : s.testBit b1 = false := by
                          cases h : s.testBit b1
                          · rfl
                          · exact absurd ⟨hi, by simpa [show b2 + 1 = b1 by omega] using h⟩ (hs.2 b2)
                        rw [this]; simp; omega
                      · rw [isIndepPath_bound hs (by omega)]; simp; omega
              · have : i = b3 ∨ i = b1 := by omega
                rcases this with rfl | rfl <;> simp
        · intro ⟨hlo, hhi⟩
          have htr : truncBits (m - 3) s = maskB (k - 1) := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [testBit_truncBits]
            by_cases hlt : i < m - 3
            · simp [hlt]
              cases hmi : (maskB (k - 1)).testBit i
              · cases hsi : s.testBit i
                · rfl
                · have ht := hhi i hsi
                  rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at ht
                  have : i = b3 ∨ i = b1 := by simpa [hmi] using ht
                  omega
              · exact hlo i hmi
            · simp [hlt]; rw [testBit_maskB]; simp [show ¬(i < 3 * (k - 1)) by omega]
          have h2f : s.testBit b2 = false := by
            cases h : s.testBit b2
            · rfl
            · have ht := hhi b2 h
              rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at ht
              have : (maskB (k - 1)).testBit b2 = false := by rw [testBit_maskB]; simp; omega
              have : b2 = b3 ∨ b2 = b1 := by simpa [this] using ht
              omega
          have hpath : isIndepPath m s := by
            refine isIndepPath_of_split (m := m - 3) (by omega)
              (by rw [htr]; exact isIndepPath_mono_bound (maskB_isIndep (k - 1)) (by omega))
              (fun i hi hsi => by
                have ht := hhi i hsi
                rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at ht
                have hmB : (maskB (k - 1)).testBit i = false := by rw [testBit_maskB]; simp [show ¬(i < 3 * (k - 1)) by omega]
                have : i = b3 ∨ i = b1 := by simpa [hmB] using ht
                omega)
              (fun i hi ⟨ha, hb⟩ => by
                by_cases h2a : i = b2
                · subst h2a; rw [h2f] at ha; cases ha
                · by_cases h2b : i + 1 = b2
                  · rw [h2b, h2f] at hb; cases hb
                  · have ht1 := hhi i ha; have ht2 := hhi (i + 1) hb
                    rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at ht1 ht2
                    have hm1 : (maskB (k - 1)).testBit i = false := by rw [testBit_maskB]; simp [show ¬(i < 3 * (k - 1)) by omega]
                    have hm2 : (maskB (k - 1)).testBit (i + 1) = false := by rw [testBit_maskB]; simp [show ¬(i + 1 < 3 * (k - 1)) by omega]
                    have : i = b3 ∨ i = b1 := by simpa [hm1] using ht1
                    have : i + 1 = b3 ∨ i + 1 = b1 := by simpa [hm2] using ht2
                    omega)
              (Or.inr (fun ⟨ha, _⟩ => by
                have hm4f : (maskB (k - 1)).testBit (m - 3 - 1) = false := by rw [testBit_maskB]; simp; omega
                have := congrArg (fun x => x.testBit (m - 3 - 1)) htr
                rw [testBit_truncBits] at this; simp [show m - 3 - 1 < m - 3 by omega] at this
                rw [this, hm4f] at ha; cases ha))
          refine ⟨hpath, ?_, htr⟩
          intro heq; subst heq
          rw [testBit_maskB] at h2f
          have : b2 < 3 * k ∧ b2 % 3 = 1 := by omega
          simp [this] at h2f)
  -- Piece 1: s[b3]=0, s[b1]=0, s[b2] free, truncBits(m-3) s ≠ maskB (k-1)
  let C1 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit b3 = false ∧ s.testBit b1 = false ∧ truncBits (m - 3) s ≠ maskB (k - 1)) (k + 1) :=
    liftPart 0 (1 <<< b2) (by omega) (fun _ h => by simp at h)
      (fun i hi => by rw [testBit_one_shiftLeft] at hi; have := of_decide_eq_true hi; omega)
      hB_bound
      (by rw [popcount_bit (by omega)]; exact Nat.le_refl _)
      PB'
      (fun s => by
        constructor
        · intro ⟨hs, h3, h1, hne⟩
          refine ⟨fun _ h => by simp at h, fun i hi hsi => ?_, isIndepPath_trunc (by omega) hs, hne⟩
          rw [testBit_one_shiftLeft]
          have hlt := hs.1 i hsi
          by_cases h3e : i = b3
          · subst h3e; rw [h3] at hsi; cases hsi
          · by_cases h1e : i = b1
            · subst h1e; rw [h1] at hsi; cases hsi
            · have : i = b2 := by omega
              subst this; simp
        · intro ⟨_, hG, hlow, hne⟩
          have h3 : s.testBit b3 = false := by
            cases h : s.testBit b3
            · rfl
            · have := hG b3 (by omega) h; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega
          have h1 : s.testBit b1 = false := by
            cases h : s.testBit b1
            · rfl
            · have := hG b1 (by omega) h; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega
          refine ⟨isIndepPath_of_split (by omega) hlow
            (fun i hi hsi => by have := hG i hi hsi; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega)
            (fun i hi ⟨ha, hb⟩ => by
              have hia : i = b2 := testBit_one_shl_eq (hG i hi ha)
              have hib : i + 1 = b2 := testBit_one_shl_eq (hG (i + 1) (by omega) hb)
              omega)
            (Or.inr (fun ⟨_, ha⟩ => by rw [h3] at ha; cases ha)), h3, h1, hne⟩)
  -- Piece 2: s[b3]=1, s[b2]=0, s[b1] free, truncBits(m-3) s ≠ maskB (k-1)
  let addG2 := (1 <<< b3) ||| (1 <<< b1)
  have hpop2 : popcount m addG2 = 2 := by
    rw [popcount_or_disjoint (fun i _ ⟨ha, hb⟩ => by
      rw [testBit_one_shiftLeft] at ha hb; have := of_decide_eq_true ha; have := of_decide_eq_true hb; omega)]
    rw [popcount_bit (by omega), popcount_bit (by omega)]
  let C2 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit b3 = true ∧ truncBits (m - 3) s ≠ maskB (k - 1)) (k + 1) :=
    liftPart (1 <<< b3) addG2 (by omega)
      (fun i hi => by rw [Nat.testBit_or, hi]; rfl)
      (fun i hi => by
        rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at hi
        rcases Bool.or_eq_true_iff.mp hi with ha | hb
        · have := of_decide_eq_true ha; omega
        · have := of_decide_eq_true hb; omega)
      hM_bound
      (by rw [hpop2]; omega)
      Pmid
      (fun s => by
        constructor
        · intro ⟨hs, h3, hne⟩
          have h4f : s.testBit (m - 4) = false := by
            cases h : s.testBit (m - 4)
            · rfl
            · exact absurd ⟨h, by simpa [show m - 4 + 1 = b3 by omega] using h3⟩ (hs.2 (m - 4))
          refine ⟨fun i hi => by rw [testBit_one_shiftLeft] at hi; rw [of_decide_eq_true hi]; exact h3,
                  fun i hi hsi => ?_, isIndepPath_trunc (by omega) hs, ?_⟩
          · rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft]
            have hlt := hs.1 i hsi
            by_cases h4e : i = m - 4
            · subst h4e; rw [h4f] at hsi; cases hsi
            · by_cases h2e : i = b2
              · subst h2e; exact absurd ⟨h3, by simpa [show b3 + 1 = b2 by omega] using hsi⟩ (hs.2 b3)
              · have : i = b3 ∨ i = b1 := by omega
                rcases this with rfl | rfl <;> simp
          · intro htr
            apply hne; apply Nat.eq_of_testBit_eq; intro i
            rw [testBit_truncBits]
            by_cases hlt4 : i < m - 4
            · have := congrArg (fun x => x.testBit i) htr
              rw [testBit_truncBits] at this; simp [hlt4] at this
              simp [show i < m - 3 by omega, this]
            · by_cases h4e : i = m - 4
              · subst h4e; simp [show m - 4 < m - 3 by omega, h4f]
                rw [testBit_maskB]; simp; omega
              · simp [show ¬(i < m - 3) by omega]
                rw [testBit_maskB]; simp; omega
        · intro ⟨hF, hG, hlow, hne4⟩
          have h3 : s.testBit b3 = true := hF b3 (by rw [testBit_one_shiftLeft]; simp)
          have h4f : s.testBit (m - 4) = false := by
            cases h : s.testBit (m - 4)
            · rfl
            · have := hG (m - 4) (by omega) h
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at this
              have : m - 4 = b3 ∨ m - 4 = b1 := by simpa using this
              omega
          refine ⟨isIndepPath_of_split (by omega) hlow
            (fun i hi hsi => by
              have := hG i hi hsi
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at this
              have : i = b3 ∨ i = b1 := by simpa using this
              omega)
            (fun i hi ⟨ha, hb⟩ => by
              have ha' := hG i hi ha
              have hb' := hG (i + 1) (by omega) hb
              rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_one_shiftLeft] at ha' hb'
              have hia : i = b3 ∨ i = b1 := by simpa using ha'
              have hib : i + 1 = b3 ∨ i + 1 = b1 := by simpa using hb'
              omega)
            (Or.inr (fun ⟨_, hb⟩ => by rw [h4f] at hb; cases hb)), h3, ?_⟩
          intro htr
          apply hne4; apply Nat.eq_of_testBit_eq; intro i
          rw [testBit_truncBits]
          by_cases hlt4 : i < m - 4
          · have := congrArg (fun x => x.testBit i) htr
            rw [testBit_truncBits] at this; simp [show i < m - 3 by omega] at this
            simp [hlt4, this]
          · simp [hlt4]; rw [testBit_maskB]; simp; omega)
  -- Piece 3: s[b3]=0, s[b2]=0, s[b1]=1, truncBits(m-3) s ≠ maskB (k-1)
  let C3 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit b3 = false ∧ s.testBit b1 = true ∧ truncBits (m - 3) s ≠ maskB (k - 1)) (k + 1) :=
    liftPart (1 <<< b1) (1 <<< b1) (by omega) (fun _ h => h)
      (fun i hi => by rw [testBit_one_shiftLeft] at hi; have := of_decide_eq_true hi; omega)
      hB_bound
      (by rw [popcount_bit (by omega)]; exact Nat.le_refl _)
      PB'
      (fun s => by
        constructor
        · intro ⟨hs, h3, h1, hne⟩
          refine ⟨fun i hi => by rw [testBit_one_shiftLeft] at hi; rw [of_decide_eq_true hi]; exact h1,
                  fun i hi hsi => ?_, isIndepPath_trunc (by omega) hs, hne⟩
          rw [testBit_one_shiftLeft]
          have hlt := hs.1 i hsi
          by_cases h3e : i = b3
          · subst h3e; rw [h3] at hsi; cases hsi
          · by_cases h2e : i = b2
            · subst h2e; exact absurd ⟨hsi, by simpa [show b2 + 1 = b1 by omega] using h1⟩ (hs.2 b2)
            · have : i = b1 := by omega
              subst this; simp
        · intro ⟨hF, hG, hlow, hne⟩
          have h1 : s.testBit b1 = true := hF b1 (by rw [testBit_one_shiftLeft]; simp)
          have h3 : s.testBit b3 = false := by
            cases h : s.testBit b3
            · rfl
            · have := hG b3 (by omega) h; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega
          refine ⟨isIndepPath_of_split (by omega) hlow
            (fun i hi hsi => by have := hG i hi hsi; rw [testBit_one_shiftLeft] at this; have := of_decide_eq_true this; omega)
            (fun i hi ⟨ha, hb⟩ => by
              have hia : i = b1 := testBit_one_shl_eq (hG i hi ha)
              have hib : i + 1 = b1 := testBit_one_shl_eq (hG (i + 1) (by omega) hb)
              omega)
            (Or.inr (fun ⟨_, ha⟩ => by rw [h3] at ha; cases ha)), h3, h1, hne⟩)
  let C13 : ExactPartition m (fun s => isIndepPath m s ∧ s.testBit b3 = false ∧ truncBits (m - 3) s ≠ maskB (k - 1)) (k + 1) :=
    unionPart C1 C3 (Nat.le_refl _) (Nat.le_refl _)
      (fun s h1 h3 => by rw [h1.2.2.1] at h3; cases h3.2.2.1)
      (fun s => by
        constructor
        · intro ⟨hs, h3, hne⟩
          cases h1 : s.testBit b1
          · exact Or.inl ⟨hs, h3, rfl, hne⟩
          · exact Or.inr ⟨hs, h3, rfl, hne⟩
        · intro h; rcases h with ⟨hs, h3, _, hne⟩ | ⟨hs, h3, _, hne⟩ <;> exact ⟨hs, h3, hne⟩)
  let C123 : ExactPartition m (fun s => isIndepPath m s ∧ truncBits (m - 3) s ≠ maskB (k - 1)) (k + 1) :=
    unionPart C13 C2 (Nat.le_refl _) (Nat.le_refl _)
      (fun s h13 h2 => by rw [h13.2.1] at h2; cases h2.2.1)
      (fun s => by
        constructor
        · intro ⟨hs, hne⟩
          cases h3 : s.testBit b3
          · exact Or.inl ⟨hs, rfl, hne⟩
          · exact Or.inr ⟨hs, rfl, hne⟩
        · intro h; rcases h with ⟨hs, _, hne⟩ | ⟨hs, _, hne⟩ <;> exact ⟨hs, hne⟩)
  exact unionPart C0 C123 (Nat.le_refl _) (Nat.le_refl _)
    (fun s h0 h123 => h123.2 h0.2.2)
    (fun s => by
      constructor
      · intro ⟨hs, hneB⟩
        by_cases htr : truncBits (m - 3) s = maskB (k - 1)
        · exact Or.inl ⟨hs, hneB, htr⟩
        · exact Or.inr ⟨hs, htr⟩
      · intro h
        rcases h with ⟨hs, hneB, _⟩ | ⟨hs, htr⟩
        · exact ⟨hs, hneB⟩
        · refine ⟨hs, ?_⟩
          intro heq; subst heq
          apply htr; apply Nat.eq_of_testBit_eq; intro i
          rw [testBit_truncBits, testBit_maskB, testBit_maskB]
          by_cases hlt : i < m - 3
          · simp [hlt]
            have hiff : i < 3 * k ↔ i < 3 * (k - 1) := by omega
            simp [hiff]
          · simp [hlt]; intro ha hb; omega)
where
  isIndepPath_mono_bound {m1 m2 s : Nat} (h : isIndepPath m1 s) (hle : m1 ≤ m2) : isIndepPath m2 s :=
    ⟨fun i hi => Nat.lt_of_lt_of_le (h.1 i hi) hle, h.2⟩

/-- Theorem B (Lower Bound): for every `k >= 3`, `I(P_{3k}) \ {B_k}` admits an exact Boolean
    interval partition with minimum upper-endpoint cardinality `>= k + 1`. -/
def theoremB : (k : Nat) → 3 ≤ k →
    ExactPartition (3 * k) (fun s => isIndepPath (3 * k) s ∧ s ≠ maskB k) (k + 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => partB3
  | k + 4, _ => theoremBStep (k + 4) (by omega) (theoremB (k + 3) (by omega))

-- ============================================================================
-- Section 8: Main Theorem (Cimpoeas Conjecture 1.12) & Exactness Upper Bounds
-- ============================================================================

/-- Main Theorem (Lower Bound, Cimpoeas Conjecture 1.12):
    For every `k >= 3` (i.e. every `n = 3k + 1 >= 10`), `I(C_{3k+1})` admits an exact Boolean
    interval partition with minimum upper-endpoint cardinality `>= k + 1 = ceil((3k+1)/3)`. -/
def cimpoeasLower (k : Nat) (hk : 3 ≤ k) :
    ExactPartition (3 * k + 1) (isIndepCycle (3 * k + 1)) (k + 1) := by
  let n := 3 * k + 1
  let bLast := 3 * k
  -- Piece 1: s[3k] = 0, s ≠ maskB k  -> theoremB k
  let P1_raw := theoremB k hk
  let C1 : ExactPartition n (fun s => isIndepCycle n s ∧ s.testBit bLast = false ∧ s ≠ maskB k) (k + 1) :=
    liftPart 0 0 (by omega : 3 * k ≤ n) (fun _ h => h)
      (fun _ h => by simp at h)
      (fun _ hs i hi => isIndepPath_bound hs.1 hi)
      (by rw [popcount_zero]; omega)
      P1_raw
      (fun s => by
        constructor
        · intro ⟨hc, hlast, hneB⟩
          refine ⟨fun _ h => by simp at h, fun i hi hsi => ?_, ?_, ?_⟩
          · exfalso
            have hlt := hc.1.1 i hsi
            have : i = bLast := by omega
            subst this; rw [hlast] at hsi; cases hsi
          · have : truncBits (3 * k) s = s := truncBits_eq_self (fun i hi => by
              by_cases he : i = bLast
              · subst he; exact hlast
              · exact isIndepPath_bound hc.1 (by omega))
            rw [this]
            exact ⟨fun i hi => by
              have hlt := hc.1.1 i hi
              by_cases he : i = bLast
              · subst he; rw [hlast] at hi; cases hi
              · omega, hc.1.2⟩
          · have : truncBits (3 * k) s = s := truncBits_eq_self (fun i hi => by
              by_cases he : i = bLast
              · subst he; exact hlast
              · exact isIndepPath_bound hc.1 (by omega))
            rw [this]; exact hneB
        · intro ⟨_, hG, hlow, hneB⟩
          have hlast : s.testBit bLast = false := by
            cases h : s.testBit bLast
            · rfl
            · have := hG bLast (by omega) h; simp at this
          have hsame : truncBits (3 * k) s = s := truncBits_eq_self (fun i hi => by
            cases h : s.testBit i
            · rfl
            · have := hG i hi h; simp at this)
          rw [hsame] at hlow hneB
          exact ⟨⟨⟨fun i hi => Nat.lt_trans (hlow.1 i hi) (by omega), hlow.2⟩,
                  fun ⟨_, hl⟩ => by
                    rw [show n - 1 = bLast by omega, hlast] at hl; cases hl⟩, hlast, hneB⟩)
  -- Piece 2: [maskB k, maskB k ||| (1 <<< 3k)] (covers maskB k and maskB k ∪ {3k})
  let g2 := maskB k ||| (1 <<< bLast)
  have hpop2 : popcount n g2 = k + 1 := by
    rw [popcount_or_disjoint (fun i _ ⟨ha, hb⟩ => by
      rw [testBit_maskB] at ha; rw [testBit_one_shiftLeft] at hb
      have := (of_decide_eq_true ha).1; have := of_decide_eq_true hb; omega)]
    rw [popcount_eq_of_le_bound (by omega : 3 * k ≤ n) (fun i hi => by
          rw [testBit_maskB]; simp [show ¬(i < 3 * k) by omega]),
        popcount_maskB, popcount_bit (by omega)]
  let C2 : ExactPartition n (fun s => s = maskB k ∨ s = g2) (k + 1) :=
    singletonIntPart (maskB k) g2
      (fun i hi => by rw [Nat.testBit_or, hi]; rfl)
      (by rw [hpop2]; exact Nat.le_refl _)
      (fun s => by
        constructor
        · intro h; rcases h with rfl | rfl
          · exact ⟨fun _ hi => hi, fun i hi => by rw [Nat.testBit_or, hi]; rfl⟩
          · exact ⟨fun i hi => by rw [Nat.testBit_or, hi]; rfl, fun _ hi => hi⟩
        · intro ⟨hlo, hhi⟩
          cases hlast : s.testBit bLast
          · left; apply Nat.eq_of_testBit_eq; intro i
            cases hmi : (maskB k).testBit i
            · cases hsi : s.testBit i
              · rfl
              · have ht := hhi i hsi
                rw [Nat.testBit_or, testBit_one_shiftLeft, hmi, Bool.false_or] at ht
                have := of_decide_eq_true ht; subst this; rw [hlast] at hsi; cases hsi
            · exact hlo i hmi
          · right; apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_or, testBit_one_shiftLeft]
            cases hmi : (maskB k).testBit i
            · by_cases he : i = bLast
              · subst he; simp [hlast]
              · simp [he]
                cases hsi : s.testBit i
                · rfl
                · have ht := hhi i hsi
                  rw [Nat.testBit_or, testBit_one_shiftLeft, hmi, Bool.false_or] at ht
                  exact absurd (of_decide_eq_true ht) he
            · simp [hlo i hmi])
  -- Piece 3: s[3k] = 1, s ≠ g2 -> shift1(theoremA k) lifted by fixing bit 3k!
  let PA := theoremA k hk
  let lenA := 3 * k - 2
  let C3 : ExactPartition n (fun s => isIndepCycle n s ∧ s.testBit bLast = true ∧ s ≠ g2) (k + 1) := by
    let ShA : ExactPartition (lenA + 1)
        (fun s => (∀ i, i < 1 → s.testBit i = false) ∧
                  (isIndepPath lenA (s >>> 1) ∧ s >>> 1 ≠ maskA k)) k :=
      shiftPart 1 PA (fun _ => Iff.rfl)
    refine liftPart (1 <<< bLast) (1 <<< bLast) (by omega : lenA + 1 ≤ n) (fun _ h => h)
      (fun i hi => by rw [testBit_one_shiftLeft] at hi; have := of_decide_eq_true hi; omega)
      (fun s hs i hi => by
        cases hsi : s.testBit i
        · rfl
        · exfalso
          have hlt := hs.2.1.1 (i - 1) (by rw [Nat.testBit_shiftRight, show 1 + (i - 1) = i by omega]; exact hsi)
          omega)
      (by rw [popcount_bit (by omega)]; exact Nat.le_refl _)
      ShA
      (fun s => by
        have htr_bit : ∀ i, i < lenA + 1 → (truncBits (lenA + 1) s).testBit i = s.testBit i :=
          fun i hi => by rw [testBit_truncBits]; simp [hi]
        constructor
        · intro ⟨hc, hlast, hne⟩
          have h0f : s.testBit 0 = false := by
            cases h : s.testBit 0
            · rfl
            · exact absurd ⟨h, by simpa [show n - 1 = bLast by omega] using hlast⟩ hc.2
          have hpen : s.testBit (bLast - 1) = false := by
            cases h : s.testBit (bLast - 1)
            · rfl
            · exact absurd ⟨h, by simpa [show bLast - 1 + 1 = bLast by omega] using hlast⟩ (hc.1.2 (bLast - 1))
          refine ⟨fun i hi => by rw [testBit_one_shiftLeft] at hi; rw [of_decide_eq_true hi]; exact hlast,
                  fun i hi hsi => by
                    rw [testBit_one_shiftLeft]
                    have hlt := hc.1.1 i hsi
                    by_cases hpe : i = bLast - 1
                    · subst hpe; rw [hpen] at hsi; cases hsi
                    · have : i = bLast := by omega
                      subst this; simp,
                  fun i hi => by
                    have hiz : i = 0 := by omega
                    rw [hiz, htr_bit 0 (by omega), h0f],
                  ⟨fun i hi => by
                    rw [Nat.testBit_shiftRight] at hi
                    rw [testBit_truncBits] at hi
                    by_cases hlt : 1 + i < lenA + 1
                    · omega
                    · simp [hlt] at hi,
                   fun i ⟨ha, hb⟩ => by
                    rw [Nat.testBit_shiftRight] at ha hb
                    rw [testBit_truncBits] at ha hb
                    by_cases h1 : 1 + i < lenA + 1 <;> by_cases h2 : 1 + (i + 1) < lenA + 1
                    · simp [h1] at ha; simp [h2] at hb
                      exact hc.1.2 (1 + i) ⟨ha, by simpa [show 1 + i + 1 = 1 + (i + 1) by omega] using hb⟩
                    · simp [h2] at hb
                    · simp [h1] at ha
                    · simp [h1] at ha⟩,
                  ?_,⟩
          intro heq
          apply hne; apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_or, testBit_one_shiftLeft, testBit_maskB]
          by_cases h0i : i = 0
          · subst h0i; rw [h0f]; simp; omega
          · by_cases hlt : i < lenA + 1
            · have ht := congrArg (fun x => x.testBit (i - 1)) heq
              rw [Nat.testBit_shiftRight, testBit_truncBits, show 1 + (i - 1) = i by omega, testBit_maskA] at ht
              simp [hlt] at ht
              have hneB : ¬ (i = bLast) := by omega
              simp [hneB, ht]
              have h1 : i - 1 < 3 * k ↔ i < 3 * k := by omega
              have h2 : (i - 1) % 3 = 0 ↔ i % 3 = 1 := by omega
              simp [h1, h2]
            · by_cases hpe : i = bLast - 1
              · subst hpe; rw [hpen]; simp; omega
              · by_cases hle : i = bLast
                · subst hle; simp [hlast]
                · rw [isIndepPath_bound hc.1 (by omega)]; simp; omega
        · intro ⟨hF, hG, hlow0, hsr, hneA⟩
          have hlast : s.testBit bLast = true := hF bLast (by rw [testBit_one_shiftLeft]; simp)
          have h0f : s.testBit 0 = false := by
            have := hlow0 0 (by omega); rw [htr_bit 0 (by omega)] at this; exact this
          have hpen : s.testBit (bLast - 1) = false := by
            cases h : s.testBit (bLast - 1)
            · rfl
            · have := hG (bLast - 1) (by omega) h; rw [testBit_one_shiftLeft] at this
              have := of_decide_eq_true this; omega
          have hpath : isIndepPath n s := by
            constructor
            · intro i hi
              by_cases hlt : i < lenA + 1
              · omega
              · have := hG i (by omega) hi; rw [testBit_one_shiftLeft] at this
                have := of_decide_eq_true this; omega
            · intro i ⟨ha, hb⟩
              by_cases h0i : i = 0
              · subst h0i; rw [h0f] at ha; cases ha
              · by_cases hlt : i + 1 < lenA + 1
                · exact hsr.2 (i - 1) ⟨by
                    rw [Nat.testBit_shiftRight, testBit_truncBits, show 1 + (i - 1) = i by omega]
                    simp [show i < lenA + 1 by omega, ha], by
                    rw [Nat.testBit_shiftRight, testBit_truncBits, show 1 + (i - 1 + 1) = i + 1 by omega]
                    simp [hlt, hb]⟩
                · by_cases he1 : i = bLast - 1
                  · subst he1; rw [hpen] at ha; cases ha
                  · by_cases he2 : i = bLast - 2
                    · subst he2; rw [show bLast - 2 + 1 = bLast - 1 by omega, hpen] at hb; cases hb
                    · have ht1 := hG i (by omega) ha; have ht2 := hG (i + 1) (by omega) hb
                      rw [testBit_one_shiftLeft] at ht1 ht2
                      have := of_decide_eq_true ht1; have := of_decide_eq_true ht2; omega
          refine ⟨⟨hpath, fun ⟨h0, _⟩ => by rw [h0f] at h0; cases h0⟩, hlast, ?_⟩
          intro heq; subst heq
          apply hneA; apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_shiftRight, testBit_truncBits, testBit_maskA]
          by_cases hlt : 1 + i < lenA + 1
          · rw [Nat.testBit_or, testBit_maskB, testBit_one_shiftLeft]
            simp [hlt, show ¬ (1 + i = bLast) by omega]
            have h1 : 1 + i < 3 * k ↔ i < 3 * k := by omega
            have h2 : (1 + i) % 3 = 1 ↔ i % 3 = 0 := by omega
            simp [h1, h2]
          · simp [hlt]; intro ha hb; omega)
  let C12 : ExactPartition n (fun s => (isIndepCycle n s ∧ s.testBit bLast = false ∧ s ≠ maskB k) ∨ (s = maskB k ∨ s = g2)) (k + 1) :=
    unionPart C1 C2 (Nat.le_refl _) (Nat.le_refl _)
      (fun s h1 h2 => by
        rcases h2 with rfl | rfl
        · exact h1.2.2 rfl
        · have : g2.testBit bLast = true := by rw [Nat.testBit_or, testBit_one_shiftLeft]; simp
          rw [this] at h1; cases h1.2.1)
      (fun s => by
        constructor
        · intro h; exact h
        · intro h; exact h)
  -- Clean exact partition covering all of I(C_{3k+1}):
  exact unionPart
    (P1 := C12)
    (P2 := C3)
    (T := isIndepCycle (3 * k + 1))
    (Nat.le_refl _) (Nat.le_refl _)
    (fun s h12 h3 => by
      rcases h12 with ⟨_, hlast, _⟩ | (rfl | rfl)
      · rw [hlast] at h3; cases h3.2.1
      · have : (maskB k).testBit bLast = false := by rw [testBit_maskB]; simp; omega
        rw [this] at h3; cases h3.2.1
      · exact h3.2.2 rfl)
    (fun s => by
      constructor
      · intro hc
        cases hlast : s.testBit bLast
        · by_cases hB : s = maskB k
          · exact Or.inl (Or.inr (Or.inl hB))
          · exact Or.inl (Or.inl ⟨hc, rfl, hB⟩)
        · by_cases hg : s = g2
          · exact Or.inl (Or.inr (Or.inr hg))
          · exact Or.inr ⟨hc, rfl, hg⟩
      · intro h
        rcases h with (⟨hc, _, _⟩ | (rfl | rfl)) | ⟨hc, _, _⟩
        · exact hc
        · exact ⟨⟨fun i hi => Nat.lt_trans ((maskB_isIndep k).1 i hi) (by omega), (maskB_isIndep k).2⟩,
                 fun ⟨h0, _⟩ => by rw [testBit_maskB] at h0; simp at h0⟩
        · refine ⟨⟨fun i hi => ?_, fun i ⟨ha, hb⟩ => ?_⟩, fun ⟨h0, _⟩ => by
            rw [Nat.testBit_or, testBit_maskB, testBit_one_shiftLeft] at h0; simp at h0; omega⟩
          · rw [Nat.testBit_or, testBit_maskB, testBit_one_shiftLeft] at hi
            rcases Bool.or_eq_true_iff.mp hi with ha | hb
            · have := (of_decide_eq_true ha).1; omega
            · have := of_decide_eq_true hb; omega
          · rw [Nat.testBit_or, testBit_maskB, testBit_one_shiftLeft] at ha hb
            rcases Bool.or_eq_true_iff.mp ha with ha1 | ha2 <;>
            rcases Bool.or_eq_true_iff.mp hb with hb1 | hb2
            · exact (maskB_isIndep k).2 i ⟨by rw [testBit_maskB]; exact ha1, by rw [testBit_maskB]; exact hb1⟩
            · have := of_decide_eq_true ha1; have := of_decide_eq_true hb2; omega
            · have := of_decide_eq_true ha2; have := of_decide_eq_true hb1; omega
            · have := of_decide_eq_true ha2; have := of_decide_eq_true hb2; omega
        · exact hc)

-- ============================================================================
-- Section 9: Maximal Independent Set Upper Bounds & Exactness Theorems
-- ============================================================================

/-- General upper bound: if `σ` is a maximal independent set of `S` (i.e., `S σ` and no `g` with
    `σ ⊆ g` and `S g` has `popcount m g > popcount m σ`), then every exact partition of `S`
    satisfies `d ≤ popcount m σ`. -/
theorem upper_bound_of_maximal {m d : Nat} {S : Nat → Prop} (P : ExactPartition m S d)
    (σ : Nat) (hσ : S σ)
    (hmax : ∀ g, S g → isSub σ g → popcount m g ≤ popcount m σ) :
    d ≤ popcount m σ := by
  rcases P.complete σ hσ with ⟨p, hp, ⟨_, hsub⟩⟩
  have hg : S p.2 := P.sound p hp p.2 ⟨P.valid_sub p hp, fun _ h => h⟩
  exact Nat.le_trans (P.valid_size p hp) (hmax p.2 hg hsub)

/-- Maximal independent set `σ_k = {0, 3, ..., 3k-3, 3k-1}` of `C_{3k+1}` (size `k + 1`). -/
def maskSigma (k : Nat) : Nat :=
  maskA k ||| (1 <<< (3 * k - 1))

theorem testBit_maskSigma (k i : Nat) (hk : 1 ≤ k) :
    (maskSigma k).testBit i = decide ((i < 3 * k - 2 ∧ i % 3 = 0) ∨ i = 3 * k - 1) := by
  unfold maskSigma
  rw [Nat.testBit_or, testBit_maskA, testBit_one_shiftLeft]
  by_cases he : i = 3 * k - 1
  · subst he; simp
  · simp only [he, decide_false, Bool.or_false, or_false]
    by_cases hlt : i < 3 * k - 2
    · have : i < 3 * k := by omega
      simp [hlt, this]
    · simp only [hlt]
      have hbad : ¬ (i < 3 * k ∧ i % 3 = 0) := by omega
      have hleft : decide (False ∧ i % 3 = 0) = false := decide_eq_false (fun h => h.1)
      rw [hleft, decide_eq_false hbad]

theorem maskSigma_isIndep (k : Nat) (hk : 1 ≤ k) :
    isIndepCycle (3 * k + 1) (maskSigma k) := by
  refine ⟨⟨fun i hi => ?_, fun i ⟨ha, hb⟩ => ?_⟩, fun ⟨_, hl⟩ => ?_⟩
  · rw [testBit_maskSigma k i hk] at hi
    rcases of_decide_eq_true hi with ⟨h1, _⟩ | rfl <;> omega
  · rw [testBit_maskSigma k i hk] at ha
    rw [testBit_maskSigma k (i + 1) hk] at hb
    rcases of_decide_eq_true ha with ⟨h1, hm1⟩ | h1 <;>
    rcases of_decide_eq_true hb with ⟨h2, hm2⟩ | h2 <;> omega
  · rw [show 3 * k + 1 - 1 = 3 * k by omega, testBit_maskSigma k (3 * k) hk] at hl
    have := of_decide_eq_true hl; omega

theorem popcount_maskSigma (k : Nat) (hk : 1 ≤ k) :
    popcount (3 * k + 1) (maskSigma k) = k + 1 := by
  have hpopA : ∀ j : Nat, popcount (3 * j) (maskA j) = j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hdisj : ∀ i, i < 3 * (j + 1) → ¬ ((maskA j).testBit i = true ∧ (1 <<< (3 * j)).testBit i = true) := by
        intro i _ ⟨h1, h2⟩
        rw [testBit_maskA] at h1; rw [testBit_one_shiftLeft] at h2
        have := (of_decide_eq_true h1).1; have := of_decide_eq_true h2; omega
      simp only [maskA]
      rw [popcount_or_disjoint hdisj,
          popcount_eq_of_le_bound (by omega : 3 * j ≤ 3 * (j + 1)) (fun i hi => by
            rw [testBit_maskA]; simp [show ¬(i < 3 * j) by omega]),
          ih, popcount_bit (by omega)]
  unfold maskSigma
  rw [popcount_or_disjoint (fun i _ ⟨h1, h2⟩ => by
    rw [testBit_maskA] at h1; rw [testBit_one_shiftLeft] at h2
    have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2; omega)]
  rw [popcount_eq_of_le_bound (by omega : 3 * k ≤ 3 * k + 1) (fun i hi => by
    rw [testBit_maskA]; simp [show ¬(i < 3 * k) by omega])]
  rw [hpopA k, popcount_bit (by omega)]

theorem maskSigma_maximal (k : Nat) (hk : 1 ≤ k) (g : Nat)
    (hg : isIndepCycle (3 * k + 1) g) (hsub : isSub (maskSigma k) g) :
    g = maskSigma k := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hsi : (maskSigma k).testBit i
  · cases hgi : g.testBit i
    · rfl
    · exfalso
      have hlt := hg.1.1 i hgi
      rw [testBit_maskSigma k i hk] at hsi
      by_cases hlast : i = 3 * k
      · subst hlast
        have h0 : g.testBit 0 = true := hsub 0 (by rw [testBit_maskSigma k 0 hk]; simp; omega)
        exact hg.2 ⟨h0, hgi⟩
      · by_cases hpen : i = 3 * k - 2
        · subst hpen
          have h1 : g.testBit (3 * k - 1) = true := hsub (3 * k - 1) (by rw [testBit_maskSigma k (3 * k - 1) hk]; simp)
          exact hg.1.2 (3 * k - 2) ⟨hgi, by simpa [show 3 * k - 2 + 1 = 3 * k - 1 by omega] using h1⟩
        · have hlt2 : i < 3 * k - 2 := by
            cases Nat.lt_or_ge i (3 * k - 2) with
            | inl h => exact h
            | inr hge =>
              have hi' : i = 3 * k - 1 := by omega
              rw [hi'] at hsi; simp at hsi
          by_cases hm1 : i % 3 = 1
          · have hp : g.testBit (i - 1) = true := hsub (i - 1) (by rw [testBit_maskSigma k (i - 1) hk]; simp; omega)
            exact hg.1.2 (i - 1) ⟨hp, by simpa [show i - 1 + 1 = i by omega] using hgi⟩
          · have hm2 : i % 3 = 2 := by
              by_cases hm0 : i % 3 = 0
              · exfalso; simp [hlt2, hm0] at hsi
              · omega
            by_cases htop : i + 1 < 3 * k - 2
            · have hn : g.testBit (i + 1) = true := hsub (i + 1) (by rw [testBit_maskSigma k (i + 1) hk]; simp; omega)
              exact hg.1.2 i ⟨hgi, hn⟩
            · omega
  · exact hsub i hsi

/-- Cimpoeas Conjecture 1.12 (Upper Bound): no exact partition of `I(C_{3k+1})` can achieve
    depth `>= k + 2` (for all `k >= 1`). -/
theorem cimpoeasUpper (k : Nat) (hk : 1 ≤ k) {d : Nat}
    (P : ExactPartition (3 * k + 1) (isIndepCycle (3 * k + 1)) d) : d ≤ k + 1 := by
  have := upper_bound_of_maximal P (maskSigma k) (maskSigma_isIndep k hk)
    (fun g hg hsub => by rw [maskSigma_maximal k hk g hg hsub]; exact Nat.le_refl _)
  rw [popcount_maskSigma k hk] at this
  exact this

/-- **Main Theorem (Complete Resolution of Cimpoeas Conjecture 1.12):**
    For every `k >= 3` (i.e. every `n = 3k + 1 >= 10`), `I(C_{3k+1})` admits an exact Boolean
    interval partition of depth `k + 1`, and no exact Boolean interval partition of `I(C_{3k+1})`
    has depth `> k + 1`. -/
theorem cimpoeas_conjecture_1_12 (k : Nat) (hk : 3 ≤ k) :
    Nonempty (ExactPartition (3 * k + 1) (isIndepCycle (3 * k + 1)) (k + 1)) ∧
    ∀ d, Nonempty (ExactPartition (3 * k + 1) (isIndepCycle (3 * k + 1)) d) → d ≤ k + 1 :=
  ⟨⟨cimpoeasLower k hk⟩, fun _ ⟨P⟩ => cimpoeasUpper k (by omega) P⟩

/-- Exactness of Theorem A: maximal independent set `τ_k = {1, 4, ..., 3k-5, 3k-3}` of
    `P_{3k-2}` (`|τ_k| = k`, `τ_k ≠ A_k`). -/
def maskTau (k : Nat) : Nat :=
  maskB (k - 1) ||| (1 <<< (3 * k - 3))

theorem theoremA_exact (k : Nat) (hk : 3 ≤ k) :
    Nonempty (ExactPartition (3 * k - 2) (fun s => isIndepPath (3 * k - 2) s ∧ s ≠ maskA k) k) ∧
    ∀ d, Nonempty (ExactPartition (3 * k - 2) (fun s => isIndepPath (3 * k - 2) s ∧ s ≠ maskA k) d) → d ≤ k := by
  refine ⟨⟨theoremA k hk⟩, fun d ⟨P⟩ => ?_⟩
  have hbitT : ∀ i, (maskTau k).testBit i = decide ((i < 3 * (k - 1) ∧ i % 3 = 1) ∨ i = 3 * k - 3) := by
    intro i; unfold maskTau; rw [Nat.testBit_or, testBit_maskB, testBit_one_shiftLeft]
    by_cases h : i = 3 * k - 3 <;> simp [h]
  have htau_ind : isIndepPath (3 * k - 2) (maskTau k) := by
    constructor
    · intro i hi; rw [hbitT] at hi
      rcases of_decide_eq_true hi with ⟨h1, _⟩ | rfl <;> omega
    · intro i ⟨ha, hb⟩; rw [hbitT i] at ha; rw [hbitT (i + 1)] at hb
      rcases of_decide_eq_true ha with ⟨_, hm1⟩ | h1 <;>
      rcases of_decide_eq_true hb with ⟨_, hm2⟩ | h2 <;> omega
  have htau_ne : maskTau k ≠ maskA k := by
    intro heq
    have h0 := congrArg (fun x => x.testBit 0) heq
    rw [hbitT, testBit_maskA] at h0
    simp [show 0 < 3 * k by omega, show ¬(0 = 3 * k - 3) by omega] at h0
  have htau_pop : popcount (3 * k - 2) (maskTau k) = k := by
    unfold maskTau
    rw [popcount_or_disjoint (fun i _ ⟨ha, hb⟩ => by
      rw [testBit_maskB] at ha; rw [testBit_one_shiftLeft] at hb
      have := (of_decide_eq_true ha).1; have := of_decide_eq_true hb; omega)]
    rw [popcount_eq_of_le_bound (by omega : 3 * (k - 1) ≤ 3 * k - 2) (fun i hi => by
      rw [testBit_maskB]; simp [show ¬(i < 3 * (k - 1)) by omega])]
    rw [popcount_maskB, popcount_bit (by omega)]; omega
  have hle := upper_bound_of_maximal P (maskTau k) ⟨htau_ind, htau_ne⟩ (fun g ⟨hg, _⟩ hsub => by
    have heq : g = maskTau k := by
      apply Nat.eq_of_testBit_eq; intro i
      cases hti : (maskTau k).testBit i
      · cases hgi : g.testBit i
        · rfl
        · exfalso
          have hlt := hg.1 i hgi
          rw [hbitT] at hti
          by_cases h0 : i = 0
          · subst h0
            have h1 : g.testBit 1 = true := hsub 1 (by rw [hbitT]; simp; omega)
            exact hg.2 0 ⟨hgi, h1⟩
          · by_cases hpen : i = 3 * k - 4
            · subst hpen
              have h1 : g.testBit (3 * k - 3) = true := hsub (3 * k - 3) (by rw [hbitT]; simp)
              exact hg.2 (3 * k - 4) ⟨hgi, by simpa [show 3 * k - 4 + 1 = 3 * k - 3 by omega] using h1⟩
            · have hne3 : i ≠ 3 * k - 3 := by
                intro he; subst he; simp at hti
              have hlt3 : i < 3 * (k - 1) := by omega
              by_cases hm2 : i % 3 = 2
              · have hp : g.testBit (i - 1) = true := hsub (i - 1) (by rw [hbitT]; simp; omega)
                exact hg.2 (i - 1) ⟨hp, by simpa [show i - 1 + 1 = i by omega] using hgi⟩
              · have hm0 : i % 3 = 0 := by
                  by_cases hm1 : i % 3 = 1
                  · exfalso; simp [hlt3, hm1] at hti
                  · omega
                have hn : g.testBit (i + 1) = true := hsub (i + 1) (by
                  rw [hbitT]
                  exact decide_eq_true (Or.inl ⟨by omega, by omega⟩))
                exact hg.2 i ⟨hgi, hn⟩
      · exact hsub i hti
    rw [heq]; exact Nat.le_refl _)
  rw [htau_pop] at hle; exact hle

/-- Exactness of Theorem B: maximal independent set `ρ_k = {0, 3, ..., 3k-3, 3k-1}` of
    `P_{3k}` (`|ρ_k| = k + 1`, `ρ_k ≠ B_k`). -/
theorem theoremB_exact (k : Nat) (hk : 3 ≤ k) :
    Nonempty (ExactPartition (3 * k) (fun s => isIndepPath (3 * k) s ∧ s ≠ maskB k) (k + 1)) ∧
    ∀ d, Nonempty (ExactPartition (3 * k) (fun s => isIndepPath (3 * k) s ∧ s ≠ maskB k) d) → d ≤ k + 1 := by
  refine ⟨⟨theoremB k hk⟩, fun d ⟨P⟩ => ?_⟩
  have hρ_ind : isIndepPath (3 * k) (maskSigma k) :=
    isIndepPath_restrict (maskSigma_isIndep k (by omega)).1 (fun i hi => by
      rw [testBit_maskSigma k i (by omega)]; simp; omega)
  have hρ_ne : maskSigma k ≠ maskB k := by
    intro heq
    have h0 := congrArg (fun x => x.testBit 0) heq
    rw [testBit_maskSigma k 0 (by omega), testBit_maskB] at h0
    simp [show 0 < 3 * k - 2 by omega] at h0
  have hρ_pop : popcount (3 * k) (maskSigma k) = k + 1 := by
    have := popcount_maskSigma k (by omega)
    rw [popcount_eq_of_le_bound (by omega : 3 * k ≤ 3 * k + 1) (fun i hi => isIndepPath_bound hρ_ind hi)] at this
    exact this
  have hle := upper_bound_of_maximal P (maskSigma k) ⟨hρ_ind, hρ_ne⟩ (fun g ⟨hg, _⟩ hsub => by
    have heq : g = maskSigma k := by
      apply Nat.eq_of_testBit_eq; intro i
      cases hsi : (maskSigma k).testBit i
      · cases hgi : g.testBit i
        · rfl
        · exfalso
          have hlt := hg.1 i hgi
          rw [testBit_maskSigma k i (by omega)] at hsi
          by_cases hpen : i = 3 * k - 2
          · subst hpen
            have h1 : g.testBit (3 * k - 1) = true := hsub (3 * k - 1) (by rw [testBit_maskSigma k (3 * k - 1) (by omega)]; simp)
            exact hg.2 (3 * k - 2) ⟨hgi, by simpa [show 3 * k - 2 + 1 = 3 * k - 1 by omega] using h1⟩
          · have hlt2 : i < 3 * k - 2 := by
              cases Nat.lt_or_ge i (3 * k - 2) with
              | inl h => exact h
              | inr hge =>
                have hi' : i = 3 * k - 1 := by omega
                rw [hi'] at hsi; simp at hsi
            by_cases hm1 : i % 3 = 1
            · have hp : g.testBit (i - 1) = true := hsub (i - 1) (by rw [testBit_maskSigma k (i - 1) (by omega)]; simp; omega)
              exact hg.2 (i - 1) ⟨hp, by simpa [show i - 1 + 1 = i by omega] using hgi⟩
            · have hm2 : i % 3 = 2 := by
                by_cases hm0 : i % 3 = 0
                · exfalso; simp [hlt2, hm0] at hsi
                · omega
              have hn : g.testBit (i + 1) = true := hsub (i + 1) (by rw [testBit_maskSigma k (i + 1) (by omega)]; simp; omega)
              exact hg.2 i ⟨hgi, hn⟩
      · exact hsub i hsi
    rw [heq]; exact Nat.le_refl _)
  rw [hρ_pop] at hle; exact hle

-- ============================================================================
-- Section 10: Exceptional Small Cycles n = 4 (sdepth = 1) and n = 7 (sdepth = 2)
-- ============================================================================

/-- Direct upper bound for `C_4`: no exact partition of `I(C_4)` has depth `>= 2`.
    Proof: `0 ∈ [F, G]` has `|G| = 2`, so `G ∈ {{0,2}, {1,3}}`; say `G = {0,2}` (`mask = 5`).
    Then the singletons `{1}` and `{3}` must lie in intervals of size `>= 2` contained in `{1,3}`,
    so both must use `G' = {1,3}`, forcing `F' = {1}` and `F'' = {3}` (or `F' = {1,3}`? impossible
    for `{1}`). Wait: `{1}` can take `[{1}, {1,3}]`, and `{3}` can take `[{3}, {3}]` (size 1 < 2!). -/
theorem small_cycle_n4_no_depth2 (P : ExactPartition 4 (isIndepCycle 4) 2) : False := by
  have hind_pair : ∀ g, isIndepCycle 4 g → popcount 4 g ≥ 2 → g = 5 ∨ g = 10 := by
    intro g hg hp
    have hlt : g < 16 := by
      have := (isIndepPathB_eq_true_iff 4 g).mpr hg.1
      unfold isIndepPathB at this
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp this).1
    have hcheck : ∀ x, x < 16 → (isIndepPathB 4 x && !(x.testBit 0 && x.testBit 3) && decide (popcount 4 x ≥ 2)) = true → x = 5 ∨ x = 10 := by decide
    apply hcheck g hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
    refine ⟨⟨(isIndepPathB_eq_true_iff 4 g).mpr hg.1, ?_⟩, hp⟩
    cases h0 : g.testBit 0
    · exact Or.inl rfl
    · cases h3 : g.testBit 3
      · exact Or.inr rfl
      · exact absurd ⟨h0, h3⟩ hg.2
  have h0_mem : isIndepCycle 4 0 := ⟨⟨fun _ h => by simp at h, fun _ ⟨h, _⟩ => by simp at h⟩, fun ⟨h, _⟩ => by simp at h⟩
  have h1_mem : isIndepCycle 4 1 := ⟨⟨fun i hi => by have := testBit_one_eq hi; omega, fun i ⟨ha, hb⟩ => by
    have h1 := testBit_one_eq ha; have h2 := testBit_one_eq hb; omega⟩, by decide⟩
  have h2_mem : isIndepCycle 4 2 := ⟨⟨fun i hi => by have := testBit_one_shl_eq (b := 1) hi; omega, fun i ⟨ha, hb⟩ => by
    have h1 := testBit_one_shl_eq (b := 1) ha; have h2 := testBit_one_shl_eq (b := 1) hb; omega⟩, by decide⟩
  have h4_mem : isIndepCycle 4 4 := ⟨⟨fun i hi => by have := testBit_one_shl_eq (b := 2) hi; omega, fun i ⟨ha, hb⟩ => by
    have h1 := testBit_one_shl_eq (b := 2) ha; have h2 := testBit_one_shl_eq (b := 2) hb; omega⟩, by decide⟩
  have h8_mem : isIndepCycle 4 8 := ⟨⟨fun i hi => by have := testBit_one_shl_eq (b := 3) hi; omega, fun i ⟨ha, hb⟩ => by
    have h1 := testBit_one_shl_eq (b := 3) ha; have h2 := testBit_one_shl_eq (b := 3) hb; omega⟩, by decide⟩
  -- Use `Fin` indices of the intervals covering 0, 1, 2, 4, 8:
  rcases P.complete 0 h0_mem with ⟨p0, hp0, h0in⟩
  have ⟨i0, hi0⟩ := List.mem_iff_get.mp hp0
  have hp0_eq : p0.1 = 0 := by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
    cases h : p0.1.testBit j
    · rfl
    · have := h0in.1 j h; simp at this
  have hg0 : p0.2 = 5 ∨ p0.2 = 10 := hind_pair p0.2 (P.sound p0 hp0 p0.2 ⟨P.valid_sub p0 hp0, fun _ h => h⟩) (P.valid_size p0 hp0)
  rcases hg0 with h5 | h10
  · -- p0 = [0, 5], so 2 and 8 are NOT in p0; their intervals must have G = 10 and contain 2, 8 resp.
    rcases P.complete 2 h2_mem with ⟨pa, hpa, hain⟩
    rcases P.complete 8 h8_mem with ⟨pb, hpb, hbin⟩
    have hga : pa.2 = 10 := by
      rcases hind_pair pa.2 (P.sound pa hpa pa.2 ⟨P.valid_sub pa hpa, fun _ h => h⟩) (P.valid_size pa hpa) with ha | ha
      · exfalso; have := hain.2 1 (by decide); rw [ha] at this; exact absurd this (by decide)
      · exact ha
    have hgb : pb.2 = 10 := by
      rcases hind_pair pb.2 (P.sound pb hpb pb.2 ⟨P.valid_sub pb hpb, fun _ h => h⟩) (P.valid_size pb hpb) with hb | hb
      · exfalso; have := hbin.2 3 (by decide); rw [hb] at this; exact absurd this (by decide)
      · exact hb
    have ha_ne_0 : pa ≠ p0 := by intro he; rw [he, h5] at hga; omega
    have hb_ne_0 : pb ≠ p0 := by intro he; rw [he, h5] at hgb; omega
    have h10_in_a : True := trivial
    -- Check that pa.1 and pb.1 cannot cover both 2 and 8 without colliding on 10!
    have hsub_10 : ∀ (p : Nat × Nat), p ∈ P.intervals → p.2 = 10 →
        (inInt p 2 → p.1 = 2) ∧ (inInt p 8 → p.1 = 8) := by
      intro p hp hp2
      have hne0 : p ≠ p0 := by intro he; rw [he, h5] at hp2; omega
      have hnot0 : ¬ inInt p 0 := fun h0 => by
        have ⟨ip, hip⟩ := List.mem_iff_get.mp hp
        exact P.disjoint ip i0 (by intro he; apply hne0; rw [← hip, ← hi0, he]) 0
          (by rw [hip]; exact h0) (by rw [hi0]; exact h0in)
      have hp1_nz : p.1 ≠ 0 := fun hz => hnot0 ⟨by rw [hz]; exact fun _ h => h, fun _ h => by simp at h⟩
      have hp1_sub : isSub p.1 10 := by rw [← hp2]; exact P.valid_sub p hp
      constructor
      · intro h2in
        have hsub2 : isSub p.1 2 := h2in.1
        have hcheck : ∀ x, x < 16 → isSubB x 2 = true → x ≠ 0 → x = 2 := by decide
        have hlt16 : p.1 < 16 := by
          have := (isIndepPathB_eq_true_iff 4 p.1).mpr (isIndepPath_of_sub hsub2 h2_mem.1)
          unfold isIndepPathB at this
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp this).1
        rw [hcheck p.1 hlt16 ((isSubB_eq_true_iff p.1 2).mpr hsub2) hp1_nz]
      · intro h8in
        have hsub8 : isSub p.1 8 := h8in.1
        have hcheck : ∀ x, x < 16 → isSubB x 8 = true → x ≠ 0 → x = 8 := by decide
        have hlt16 : p.1 < 16 := by
          have := (isIndepPathB_eq_true_iff 4 p.1).mpr (isIndepPath_of_sub hsub8 h8_mem.1)
          unfold isIndepPathB at this
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp this).1
        rw [hcheck p.1 hlt16 ((isSubB_eq_true_iff p.1 8).mpr hsub8) hp1_nz]
    have ha1 : pa.1 = 2 := (hsub_10 pa hpa hga).1 hain
    have hb1 : pb.1 = 8 := (hsub_10 pb hpb hgb).2 hbin
    have ⟨ia, hia⟩ := List.mem_iff_get.mp hpa
    have ⟨ib, hib⟩ := List.mem_iff_get.mp hpb
    have hne_ab : ia ≠ ib := by intro he; have := congrArg (fun k => (P.intervals.get k).1) he; rw [hia, hib, ha1, hb1] at this; omega
    exact P.disjoint ia ib hne_ab 10
      (by rw [hia]; exact ⟨by rw [ha1]; exact (isSubB_eq_true_iff 2 10).mp (by decide), by rw [hga]; exact fun _ h => h⟩)
      (by rw [hib]; exact ⟨by rw [hb1]; exact (isSubB_eq_true_iff 8 10).mp (by decide), by rw [hgb]; exact fun _ h => h⟩)
  · -- Symmetric: p0 = [0, 10], so 1 and 4 must have G = 5 and collide on 5!
    rcases P.complete 1 h1_mem with ⟨pa, hpa, hain⟩
    rcases P.complete 4 h4_mem with ⟨pb, hpb, hbin⟩
    have hga : pa.2 = 5 := by
      rcases hind_pair pa.2 (P.sound pa hpa pa.2 ⟨P.valid_sub pa hpa, fun _ h => h⟩) (P.valid_size pa hpa) with ha | ha
      · exact ha
      · exfalso; have := hain.2 0 (by decide); rw [ha] at this; exact absurd this (by decide)
    have hgb : pb.2 = 5 := by
      rcases hind_pair pb.2 (P.sound pb hpb pb.2 ⟨P.valid_sub pb hpb, fun _ h => h⟩) (P.valid_size pb hpb) with hb | hb
      · exact hb
      · exfalso; have := hbin.2 2 (by decide); rw [hb] at this; exact absurd this (by decide)
    have hsub_5 : ∀ (p : Nat × Nat), p ∈ P.intervals → p.2 = 5 →
        (inInt p 1 → p.1 = 1) ∧ (inInt p 4 → p.1 = 4) := by
      intro p hp hp2
      have hne0 : p ≠ p0 := by intro he; rw [he, h10] at hp2; omega
      have hnot0 : ¬ inInt p 0 := fun h0 => by
        have ⟨ip, hip⟩ := List.mem_iff_get.mp hp
        exact P.disjoint ip i0 (by intro he; apply hne0; rw [← hip, ← hi0, he]) 0
          (by rw [hip]; exact h0) (by rw [hi0]; exact h0in)
      have hp1_nz : p.1 ≠ 0 := fun hz => hnot0 ⟨by rw [hz]; exact fun _ h => h, fun _ h => by simp at h⟩
      constructor
      · intro h1in
        have hcheck : ∀ x, x < 16 → isSubB x 1 = true → x ≠ 0 → x = 1 := by decide
        have hlt16 : p.1 < 16 := by
          have := (isIndepPathB_eq_true_iff 4 p.1).mpr (isIndepPath_of_sub h1in.1 h1_mem.1)
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp this).1
        rw [hcheck p.1 hlt16 ((isSubB_eq_true_iff p.1 1).mpr h1in.1) hp1_nz]
      · intro h4in
        have hcheck : ∀ x, x < 16 → isSubB x 4 = true → x ≠ 0 → x = 4 := by decide
        have hlt16 : p.1 < 16 := by
          have := (isIndepPathB_eq_true_iff 4 p.1).mpr (isIndepPath_of_sub h4in.1 h4_mem.1)
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp this).1
        rw [hcheck p.1 hlt16 ((isSubB_eq_true_iff p.1 4).mpr h4in.1) hp1_nz]
    have ha1 : pa.1 = 1 := (hsub_5 pa hpa hga).1 hain
    have hb1 : pb.1 = 4 := (hsub_5 pb hpb hgb).2 hbin
    have ⟨ia, hia⟩ := List.mem_iff_get.mp hpa
    have ⟨ib, hib⟩ := List.mem_iff_get.mp hpb
    have hne_ab : ia ≠ ib := by intro he; have := congrArg (fun k => (P.intervals.get k).1) he; rw [hia, hib, ha1, hb1] at this; omega
    exact P.disjoint ia ib hne_ab 5
      (by rw [hia]; exact ⟨by rw [ha1]; exact (isSubB_eq_true_iff 1 5).mp (by decide), by rw [hga]; exact fun _ h => h⟩)
      (by rw [hib]; exact ⟨by rw [hb1]; exact (isSubB_eq_true_iff 4 5).mp (by decide), by rw [hgb]; exact fun _ h => h⟩)

/-- Alternating-sum (Cimpoeas Theorem 2.4) weight `(-1)^{3 - |s|}` for `C_7`. -/
def altWeight7 (s : Nat) : Int :=
  if (3 - popcount 7 s) % 2 = 0 then 1 else -1

/-- Sum of `f` over a list of integers, accumulating into `Int`. -/
def sumInt {α : Type} (L : List α) (f : α → Int) : Int :=
  L.foldl (fun acc x => acc + f x) 0

private theorem sumInt_fold_add {α : Type} (L : List α) (f : α → Int) (a : Int) :
    L.foldl (fun acc x => acc + f x) a = a + sumInt L f := by
  unfold sumInt
  have hgen : ∀ (xs : List α) (b c : Int),
      xs.foldl (fun acc x => acc + f x) (b + c) = b + xs.foldl (fun acc x => acc + f x) c := by
    intro xs
    induction xs with
    | nil => intro b c; rfl
    | cons x xs ih =>
      intro b c; simp only [List.foldl_cons]
      rw [Int.add_assoc, ih]
  have := hgen L a 0
  rw [Int.add_zero] at this
  exact this

theorem sumInt_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumInt (x :: xs) f = f x + sumInt xs f := by
  unfold sumInt; simp only [List.foldl_cons, Int.zero_add]
  exact sumInt_fold_add xs f (f x)

theorem sumInt_zero {α : Type} (L : List α) : sumInt L (fun _ => (0 : Int)) = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [sumInt_cons, ih]; omega

theorem sumInt_add {α : Type} (L : List α) (f g : α → Int) :
    sumInt L (fun x => f x + g x) = sumInt L f + sumInt L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    sumInt A (fun a => sumInt B (fun b => f a b)) =
    sumInt B (fun b => sumInt A (fun a => f a b)) := by
  induction A with
  | nil =>
    rw [show sumInt ([] : List α) (fun a => sumInt B (fun b => f a b)) = 0 from rfl]
    symm; exact sumInt_zero B
  | cons a as ih =>
    rw [sumInt_cons, ih, ← sumInt_add]
    congr 1; funext b; rw [sumInt_cons]

theorem sumInt_nonneg {α : Type} (L : List α) (f : α → Int) (h : ∀ x ∈ L, f x ≥ 0) :
    sumInt L f ≥ 0 := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [sumInt_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- Binary-tree sum over all `m`-bit numbers extending `acc` (recursion depth `m`!). -/
def sumBits : Nat → Nat → (Nat → Int) → Int
  | 0, acc, f => f acc
  | m + 1, acc, f => sumBits m acc f + sumBits m (acc ||| (1 <<< m)) f

theorem sumBits_zero (m acc : Nat) : sumBits m acc (fun _ => (0 : Int)) = 0 := by
  induction m generalizing acc with
  | zero => rfl
  | succ m ih => simp [sumBits, ih]

theorem sumBits_add (m acc : Nat) (f g : Nat → Int) :
    sumBits m acc (fun s => f s + g s) = sumBits m acc f + sumBits m acc g := by
  induction m generalizing acc with
  | zero => rfl
  | succ m ih => simp only [sumBits, ih]; omega

theorem sumBits_congr (m acc : Nat) (f g : Nat → Int)
    (h : ∀ s, (∀ i, i ≥ m → s.testBit i = acc.testBit i) → f s = g s) :
    sumBits m acc f = sumBits m acc g := by
  induction m generalizing acc with
  | zero =>
    exact h acc (fun _ _ => rfl)
  | succ m ih =>
    simp only [sumBits]
    congr 1
    · apply ih acc; intro s hs
      have hge : ∀ i, i ≥ m + 1 → s.testBit i = acc.testBit i := fun i hi => hs i (by omega)
      exact h s hge
    · apply ih (acc ||| (1 <<< m)); intro s hs
      apply h s; intro i hi
      rw [hs i (by omega), Nat.testBit_or, testBit_one_shiftLeft]
      simp [show ¬(i = m) by omega]

theorem sumBits_swap {α : Type} (m acc : Nat) (L : List α) (f : α → Nat → Int) :
    sumBits m acc (fun s => sumInt L (fun a => f a s)) =
    sumInt L (fun a => sumBits m acc (fun s => f a s)) := by
  induction L with
  | nil =>
    rw [show sumInt ([] : List α) (fun a => sumBits m acc (fun s => f a s)) = 0 from rfl]
    exact sumBits_zero m acc
  | cons a as ih =>
    have h1 : (fun s => sumInt (a :: as) (fun x => f x s)) =
              (fun s => f a s + sumInt as (fun x => f x s)) := by
      funext s; exact sumInt_cons a as (fun x => f x s)
    rw [h1, sumBits_add, ih, sumInt_cons]

/-- The 7 maximal independent sets of `C_7`, each of size 3. -/
def maxIndepC7 : List Nat := [21, 42, 84, 41, 82, 37, 74]

/-- Check that every `g ∈ maxIndepC7` and every `f ⊆ g` has nonnegative alternating sum over `I(C_7)`. -/
def checkAllIntC7 : Bool :=
  maxIndepC7.all (fun g =>
    allBits 7 0 (fun f =>
      if isSubB f g then decide (sumBits 7 0 (fun s => if inIntB (f, g) s then altWeight7 s else 0) ≥ 0) else true))

theorem checkAllIntC7_true : checkAllIntC7 = true := by decide

theorem isIndepCycle7_size3_mem :
    allBits 7 0 (fun g =>
      if isIndepPathB 7 g && !(g.testBit 0 && g.testBit 6) && (popcount 7 g == 3)
      then maxIndepC7.contains g else true) = true := by decide

theorem isIndepCycle7_le3 :
    allBits 7 0 (fun g =>
      if isIndepPathB 7 g && !(g.testBit 0 && g.testBit 6)
      then decide (popcount 7 g ≤ 3) else true) = true := by decide

/-- The alternating sum over `I(C_7)` equals `-1 < 0` (since `f(I(C_7)) = (1, 7, 14, 7)`). -/
theorem alt_sum_C7_eq_neg_one :
    sumBits 7 0 (fun s =>
      if isIndepPathB 7 s && !(s.testBit 0 && s.testBit 6) then altWeight7 s else 0) = -1 := by
  decide

/-- Boolean membership in `I(C_7)` for `s < 128`. -/
def isIndepCycle7B (s : Nat) : Bool :=
  isIndepPathB 7 s && !(s.testBit 0 && s.testBit 6)

theorem isIndepCycle7B_eq_true_iff (s : Nat) :
    isIndepCycle7B s = true ↔ isIndepCycle 7 s := by
  unfold isIndepCycle7B isIndepCycle
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    refine ⟨(isIndepPathB_eq_true_iff 7 s).mp h.1, fun ⟨h0, h6⟩ => ?_⟩
    rcases h.2 with h0f | h6f
    · rw [h0] at h0f; cases h0f
    · rw [h6] at h6f; cases h6f
  · intro ⟨hp, hnc⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    refine ⟨(isIndepPathB_eq_true_iff 7 s).mpr hp, ?_⟩
    cases h0 : s.testBit 0
    · exact Or.inl rfl
    · cases h6 : s.testBit 6
      · exact Or.inr rfl
      · exact absurd ⟨h0, h6⟩ hnc

/-- No exact partition of `I(C_7)` can achieve depth `>= 3` (Cimpoeas alpha-vector proof). -/
theorem small_cycle_n7_no_depth3 (P : ExactPartition 7 (isIndepCycle 7) 3) : False := by
  have hcount : ∀ s, (∀ i, i ≥ 7 → s.testBit i = (0 : Nat).testBit i) →
      sumInt P.intervals (fun p => if inIntB p s then altWeight7 s else 0) =
      (if isIndepCycle7B s then altWeight7 s else 0) := by
    intro s _
    have hsum_ind : ∀ (L : List (Nat × Nat)) (w : Int),
        sumInt L (fun p => if inIntB p s then w else 0) =
        (countCov L s : Int) * w := by
      intro L w
      unfold countCov
      have hgen : ∀ (xs : List (Nat × Nat)) (a : Nat),
          sumInt xs (fun p => if inIntB p s then w else 0) + Int.ofNat a * w =
          Int.ofNat (xs.foldl (fun acc p => if inIntB p s then acc + 1 else acc) a) * w := by
        intro xs
        induction xs with
        | nil => intro a; show 0 + Int.ofNat a * w = Int.ofNat a * w; omega
        | cons p ps ih =>
          intro a
          rw [sumInt_cons]; simp only [List.foldl_cons]
          cases hb : inIntB p s
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]; exact ih a
          · simp only [↓reduceIte]
            have := ih (a + 1)
            rw [show Int.ofNat (a + 1) = Int.ofNat a + 1 from rfl, Int.add_mul, Int.one_mul] at this
            omega
      have := hgen L 0
      change sumInt L (fun p => if inIntB p s then w else 0) =
             Int.ofNat (L.foldl (fun acc p => if inIntB p s then acc + 1 else acc) 0) * w
      have hz : Int.ofNat 0 * w = 0 := by simp
      rw [hz, Int.add_zero] at this
      exact this
    rw [hsum_ind P.intervals (altWeight7 s)]
    cases hm : isIndepCycle7B s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ isIndepCycle 7 s := fun hc => by
        have := (isIndepCycle7B_eq_true_iff s).mpr hc; rw [this] at hm; cases hm
      have hzero : countCov P.intervals s = 0 := (countCov_eq_zero_iff P.intervals s).mpr
        (fun p hp hin => hnot (P.sound p hp s hin))
      rw [hzero]; simp
    · simp only [↓reduceIte]
      have hc : isIndepCycle 7 s := (isIndepCycle7B_eq_true_iff s).mp hm
      have hone : countCov P.intervals s = 1 := (countCov_eq_one_iff P.intervals s).mpr
        ⟨P.complete s hc, fun i j hne hi hj => P.disjoint i j hne s hi hj⟩
      rw [hone]; simp
  have hL : sumBits 7 0 (fun s => if isIndepCycle7B s then altWeight7 s else 0) =
      sumInt P.intervals (fun p =>
        sumBits 7 0 (fun s => if inIntB p s then altWeight7 s else 0)) := by
    rw [← sumBits_swap]
    exact sumBits_congr 7 0 _ _ (fun s hs => (hcount s hs).symm)
  have hge0 : sumInt P.intervals (fun p =>
      sumBits 7 0 (fun s => if inIntB p s then altWeight7 s else 0)) ≥ 0 := by
    apply sumInt_nonneg
    intro p hp
    have hsub : isSub p.1 p.2 := P.valid_sub p hp
    have hsz3 : popcount 7 p.2 ≥ 3 := P.valid_size p hp
    have hg_cyc : isIndepCycle 7 p.2 := P.sound p hp p.2 ⟨hsub, fun _ h => h⟩
    have hg_b : isIndepCycle7B p.2 = true := (isIndepCycle7B_eq_true_iff p.2).mpr hg_cyc
    have hg_lt : p.2 < 128 := by
      have hpB := (isIndepPathB_eq_true_iff 7 p.2).mpr hg_cyc.1
      unfold isIndepPathB at hpB
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hpB).1
    have hhi_g : ∀ i, i ≥ 7 → p.2.testBit i = (0 : Nat).testBit i := fun i hi => by
      rw [Nat.zero_testBit]
      have hpow : 128 ≤ 2 ^ i := by
        calc 128 = 2 ^ 7 := rfl
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
      exact testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hg_lt hpow)
    have hle3 : popcount 7 p.2 ≤ 3 := by
      have hok := allBits_sound 7 0 _ isIndepCycle7_le3 p.2 hhi_g (fun _ _ => Nat.zero_testBit _)
      rw [show (isIndepPathB 7 p.2 && !(p.2.testBit 0 && p.2.testBit 6)) = true from hg_b] at hok
      exact of_decide_eq_true hok
    have hsz_eq : popcount 7 p.2 = 3 := Nat.le_antisymm hle3 hsz3
    have hmem_g : p.2 ∈ maxIndepC7 := by
      have hok := allBits_sound 7 0 _ isIndepCycle7_size3_mem p.2 hhi_g (fun _ _ => Nat.zero_testBit _)
      have hcnd : (isIndepPathB 7 p.2 && !(p.2.testBit 0 && p.2.testBit 6) && (popcount 7 p.2 == 3)) = true := by
        rw [show (isIndepPathB 7 p.2 && !(p.2.testBit 0 && p.2.testBit 6)) = true from hg_b,
            beq_iff_eq.mpr hsz_eq]; rfl
      rw [hcnd] at hok
      exact List.contains_iff_mem.mp hok
    have hf_lt : p.1 < 128 := by
      have hpB := (isIndepPathB_eq_true_iff 7 p.1).mpr (isIndepPath_of_sub hsub hg_cyc.1)
      unfold isIndepPathB at hpB
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hpB).1
    have hhi_f : ∀ i, i ≥ 7 → p.1.testBit i = (0 : Nat).testBit i := fun i hi => by
      rw [Nat.zero_testBit]
      have hpow : 128 ≤ 2 ^ i := by
        calc 128 = 2 ^ 7 := rfl
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
      exact testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hf_lt hpow)
    have hall_g := List.all_eq_true.mp checkAllIntC7_true p.2 hmem_g
    have hok_f := allBits_sound 7 0 _ hall_g p.1 hhi_f (fun _ _ => Nat.zero_testBit _)
    rw [(isSubB_eq_true_iff p.1 p.2).mpr hsub] at hok_f
    exact of_decide_eq_true hok_f
  have hneg : sumBits 7 0 (fun s => if isIndepCycle7B s then altWeight7 s else 0) = -1 := alt_sum_C7_eq_neg_one
  rw [hL] at hneg
  omega

end CimpoeasCycleSdepth

