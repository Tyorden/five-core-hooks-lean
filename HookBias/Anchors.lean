module

public import Mathlib

@[expose] public section

/-!
Dec 12 2026. Anchors file.
Source: N. D. Baruah, H. Das, P. J. Mahanta, M. P. Saikia, "Hook Length Biases in t-Core
Partitions", arXiv:2603.10140 (v2, 12 Mar 2026), Conjecture 1.5:
"For all n ≥ 0, we have a_{5,1}(n) ≥ a_{5,3}(n) ≥ a_{5,6}(n)",
where a_{t,k}(n) counts the hooks of length k in all the t-core partitions of n, and a t-core
partition is one in which no hook length is divisible by t.
-/

namespace HookBias

/-- `l` is a partition of `n`: positive parts, listed in weakly decreasing order, summing to `n`. -/
def IsPartitionOf (n : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (fun a b => b ≤ a) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n

/-- The boxes of the Young diagram of `l`, rows and columns numbered from 0:
the pairs `(i, j)` with `i < length l` and `j < l[i]`. (Every such `j` is below `l.sum`.) -/
def boxes (l : List ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range l.length ×ˢ Finset.range l.sum).filter (fun p => p.2 < l.getD p.1 0)

/-- Hook length of box `(i, j)`: the boxes to its right in row `i` (there are `l[i] - j - 1`),
plus the boxes below it in column `j` (the rows `k > i` with `l[k] > j`), plus 1. -/
def hookLength (l : List ℕ) (i j : ℕ) : ℕ :=
  (l.getD i 0 - j - 1) + ((l.drop (i + 1)).countP (fun x => j < x)) + 1

/-- `l` is a `t`-core: no hook length is divisible by `t`. -/
def IsCore (t : ℕ) (l : List ℕ) : Prop :=
  ∀ p ∈ boxes l, ¬ (t ∣ hookLength l p.1 p.2)

/-- The number of hooks of length `k` in the partition `l`. -/
def hookCount (k : ℕ) (l : List ℕ) : ℕ :=
  ((boxes l).filter (fun p => hookLength l p.1 p.2 = k)).card


/-! ## Proof machinery  -/

/-- Row test: every box of a new top row of length `a`, sitting on `rest`, has hook length
not divisible by `t`. -/
def rowOK (t a : ℕ) (rest : List ℕ) : Bool :=
  (List.range a).all (fun j => !((a - j - 1 + rest.countP (fun x => j < x) + 1) % t == 0))

def coreRec (t : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest => rowOK t a rest && coreRec t rest

/-- Bottom-up generation: prepend rows of non-decreasing size, keeping only rows that pass. -/
def gen (t : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, r, acc => if r = 0 then [acc] else []
  | f + 1, r, acc => if r = 0 then [acc] else
      (List.range' (max 1 (acc.headD 0)) (r + 1 - max 1 (acc.headD 0))).flatMap
        (fun a => if rowOK t a acc then gen t f (r - a) (a :: acc) else [])

theorem le_sum_of_mem' {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem getD_le_sum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.getD_cons_succ, List.sum_cons]; have := ih i; omega

theorem mem_boxes (l : List ℕ) (p : ℕ × ℕ) :
    p ∈ boxes l ↔ p.1 < l.length ∧ p.2 < l.getD p.1 0 := by
  unfold boxes
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, lt_of_lt_of_le h3 (getD_le_sum l p.1)⟩, h3⟩

theorem rowOK_iff (t a : ℕ) (rest : List ℕ) :
    rowOK t a rest = true ↔
      ∀ j < a, ¬ t ∣ (a - j - 1 + rest.countP (fun x => j < x) + 1) := by
  unfold rowOK
  simp [List.all_eq_true, List.mem_range, Nat.dvd_iff_mod_eq_zero]

theorem isCore_iff_idx (t : ℕ) (l : List ℕ) :
    IsCore t l ↔ ∀ i < l.length, ∀ j < l.getD i 0, ¬ t ∣ hookLength l i j := by
  unfold IsCore
  constructor
  · intro h i hi j hj; exact h (i, j) ((mem_boxes l (i, j)).2 ⟨hi, hj⟩)
  · intro h p hp; have := (mem_boxes l p).1 hp; exact h p.1 this.1 p.2 this.2

theorem idx_iff_coreRec (t : ℕ) (l : List ℕ) :
    (∀ i < l.length, ∀ j < l.getD i 0, ¬ t ∣ hookLength l i j) ↔ coreRec t l = true := by
  induction l with
  | nil => simp [coreRec]
  | cons a rest ih =>
    simp only [coreRec, Bool.and_eq_true, rowOK_iff, ← ih]
    have h0 : ∀ j, hookLength (a :: rest) 0 j = a - j - 1 + rest.countP (fun x => j < x) + 1 := by
      intro j; simp [hookLength]
    have hs : ∀ i j, hookLength (a :: rest) (i + 1) j = hookLength rest i j := by
      intro i j; simp [hookLength]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, fun i hi j hj => ?_⟩
      · have := h 0 (by simp) j (by simpa using hj); rwa [h0] at this
      · have := h (i + 1) (by simpa using hi) j (by simpa using hj); rwa [hs] at this
    · rintro ⟨h1, h2⟩ i hi j hj
      cases i with
      | zero => rw [h0]; exact h1 j (by simpa using hj)
      | succ i => rw [hs]; exact h2 i (by simpa using hi) j (by simpa using hj)

theorem isCore_iff_coreRec (t : ℕ) (l : List ℕ) : IsCore t l ↔ coreRec t l = true :=
  (isCore_iff_idx t l).trans (idx_iff_coreRec t l)

def Good (t : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (fun a b => b ≤ a) ∧ (∀ x ∈ l, 0 < x) ∧ coreRec t l = true

theorem le_headD {acc : List ℕ} (h : acc.Pairwise (fun a b => b ≤ a)) :
    ∀ x ∈ acc, x ≤ acc.headD 0 := by
  cases acc with
  | nil => simp
  | cons b l =>
    intro x hx
    simp only [List.pairwise_cons] at h
    simp only [List.mem_cons] at hx
    simp only [List.headD_cons]
    rcases hx with rfl | hx
    · exact le_refl _
    · exact h.1 x hx

theorem gen_sound (t : ℕ) : ∀ f r acc, Good t acc → ∀ l ∈ gen t f r acc,
    Good t l ∧ l.sum = r + acc.sum := by
  intro f
  induction f with
  | zero =>
    intro r acc hacc l hl
    by_cases hr : r = 0
    · simp [gen, hr] at hl; subst hl; exact ⟨hacc, by simp [hr]⟩
    · simp [gen, hr] at hl
  | succ f ih =>
    intro r acc hacc l hl
    by_cases hr : r = 0
    · simp [gen, hr] at hl; subst hl; exact ⟨hacc, by simp [hr]⟩
    · simp only [gen, hr, ite_false, List.mem_flatMap, List.mem_range'_1] at hl
      obtain ⟨a, ⟨ha1, ha2⟩, hl⟩ := hl
      by_cases hrow : rowOK t a acc = true
      · simp only [hrow, ite_true] at hl
        have hgood : Good t (a :: acc) := by
          obtain ⟨hp, hpos, hc⟩ := hacc
          refine ⟨?_, ?_, ?_⟩
          · refine List.Pairwise.cons ?_ hp
            intro x hx; have := le_headD hp x hx; omega
          · intro x hx; simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · omega
            · exact hpos x hx
          · simp [coreRec, hrow, hc]
        obtain ⟨hg, hs⟩ := ih (r - a) (a :: acc) hgood l hl
        refine ⟨hg, ?_⟩
        rw [hs, List.sum_cons]; omega
      · simp [hrow] at hl

theorem coreRec_append (t : ℕ) (q m : List ℕ) (h : coreRec t (q ++ m) = true) :
    coreRec t m = true := by
  induction q with
  | nil => simpa using h
  | cons b q ih =>
    simp only [List.cons_append, coreRec, Bool.and_eq_true] at h
    exact ih h.2

theorem gen_complete (t : ℕ) : ∀ f (p acc : List ℕ), Good t (p ++ acc) → p.sum ≤ f →
    p ++ acc ∈ gen t f p.sum acc := by
  intro f
  induction f with
  | zero =>
    intro p acc hg hf
    have hp : p.sum = 0 := by omega
    have : p = [] := by
      cases p with
      | nil => rfl
      | cons b q =>
        have hb : 0 < b := hg.2.1 b (by simp)
        simp only [List.sum_cons] at hp; omega
    subst this; simp [gen]
  | succ f ih =>
    intro p acc hg hf
    rcases List.eq_nil_or_concat p with rfl | ⟨q, a, rfl⟩
    · simp [gen]
    · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at hg hf ⊢
      obtain ⟨hp, hpos, hc⟩ := hg
      have ha : 0 < a := hpos a (by simp)
      have hsum : (q ++ [a]).sum = q.sum + a := by simp
      rw [hsum] at hf ⊢
      have hr : q.sum + a ≠ 0 := by omega
      have hhead : acc.headD 0 ≤ a := by
        have hp2 : (a :: acc).Pairwise (fun a b => b ≤ a) :=
          (List.pairwise_append.1 hp).2.1
        cases acc with
        | nil => simp
        | cons b l => simp only [List.pairwise_cons] at hp2; simpa using hp2.1 b (by simp)
      have hc2 : coreRec t (a :: acc) = true := coreRec_append t q _ hc
      have hrow : rowOK t a acc = true := by
        simp only [coreRec, Bool.and_eq_true] at hc2; exact hc2.1
      simp only [gen, hr, ite_false, List.mem_flatMap, List.mem_range'_1]
      refine ⟨a, ⟨by omega, by omega⟩, ?_⟩
      simp only [hrow, ite_true]
      have := ih q (a :: acc) ⟨hp, hpos, hc⟩ (by omega)
      have e : q.sum + a - a = q.sum := by omega
      rw [e]; exact this

theorem mem_gen_iff (t n : ℕ) (l : List ℕ) :
    l ∈ gen t n n [] ↔ IsPartitionOf n l ∧ IsCore t l := by
  rw [isCore_iff_coreRec]
  constructor
  · intro h
    obtain ⟨⟨hp, hpos, hc⟩, hs⟩ := gen_sound t n n [] ⟨by simp, by simp, rfl⟩ l h
    exact ⟨⟨hp, hpos, by simpa using hs⟩, hc⟩
  · rintro ⟨⟨hp, hpos, hs⟩, hc⟩
    have := gen_complete t n l [] (by simpa using ⟨hp, hpos, hc⟩) (by omega)
    simpa [hs] using this

/-! ## Anchors: small facts stated in the source, and non-emptiness -/

-- Source (v2, Sec. 1): "a_{4,1}(4) = 1 < a_{4,2}(4) = 2"
theorem anchor_a4_4 : ∃ S : Finset (List ℕ), (∀ l, l ∈ S ↔ IsPartitionOf 4 l ∧ IsCore 4 l) ∧
    (∑ l ∈ S, hookCount 1 l) = 1 ∧ (∑ l ∈ S, hookCount 2 l) = 2 :=
  ⟨(gen 4 4 4 []).toFinset, fun l => by rw [List.mem_toFinset, mem_gen_iff], by decide, by decide⟩

-- Source: "a_{4,2}(3) = 2 < a_{4,3}(3) = 3"
theorem anchor_a4_3 : ∃ S : Finset (List ℕ), (∀ l, l ∈ S ↔ IsPartitionOf 3 l ∧ IsCore 4 l) ∧
    (∑ l ∈ S, hookCount 2 l) = 2 ∧ (∑ l ∈ S, hookCount 3 l) = 3 :=
  ⟨(gen 4 3 3 []).toFinset, fun l => by rw [List.mem_toFinset, mem_gen_iff], by decide, by decide⟩

-- Source: "(6,3,2,1) is a 4-core partition of 12"
theorem anchor_6321 : IsPartitionOf 12 [6, 3, 2, 1] ∧ IsCore 4 [6, 3, 2, 1] := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  rw [isCore_iff_coreRec]; decide

-- Textbook hook lengths of (3,1): 4, 2, 1 in row 1 and 1 in row 2.
theorem anchor_hooks_31 : hookLength [3, 1] 0 0 = 4 ∧ hookLength [3, 1] 0 1 = 2 ∧
    hookLength [3, 1] 0 2 = 1 ∧ hookLength [3, 1] 1 0 = 1 ∧ (boxes [3, 1]).card = 4 := by decide

-- (2,1) is not a 3-core (its corner hook has length 3); (1) is.
theorem anchor_not_core : ¬ IsCore 3 [2, 1] ∧ IsCore 3 [1] := by
  rw [isCore_iff_coreRec, isCore_iff_coreRec]; decide

-- Non-emptiness: one explicit 5-core partition of 93 (from the Dec 9 list).
theorem anchor_nonempty_93 :
    IsPartitionOf 93 [9, 6, 6, 6, 6, 5, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1] ∧
    IsCore 5 [9, 6, 6, 6, 6, 5, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1] := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_⟩
  rw [isCore_iff_coreRec]; decide

-- The number of 5-core partitions of 93 is 46 (the Dec 9 program and the generating function).
theorem anchor_count_93 : (gen 5 93 93 []).toFinset.card = 46 := by decide +kernel

end HookBias
