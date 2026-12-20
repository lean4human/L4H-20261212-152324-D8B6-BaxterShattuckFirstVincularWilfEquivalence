import Target

-- Piece 0: Basic list-permutation bridge and powered Catalan triangle

def Av2314List (l : List ℕ) : Prop :=
  ∀ i₁ i₃ i₄ : ℕ, (h1 : i₁ + 1 < l.length) → (h3 : i₃ < l.length) → (h4 : i₄ < l.length) →
    i₁ + 1 < i₃ → i₃ < i₄ →
    ¬ (l[i₃] < l[i₁] ∧ l[i₁] < l[i₁ + 1] ∧ l[i₁ + 1] < l[i₄])

def Av1234List (l : List ℕ) : Prop :=
  ∀ i₁ i₂ i₄ : ℕ, (h1 : i₁ < l.length) → (h2 : i₂ + 1 < l.length) → (h4 : i₄ < l.length) →
    i₁ < i₂ → i₂ + 1 < i₄ →
    ¬ (l[i₁] < l[i₂] ∧ l[i₂] < l[i₂ + 1] ∧ l[i₂ + 1] < l[i₄])

def Av1324List (l : List ℕ) : Prop :=
  ∀ i₁ i₂ i₄ : ℕ, (h1 : i₁ < l.length) → (h2 : i₂ + 1 < l.length) → (h4 : i₄ < l.length) →
    i₁ < i₂ → i₂ + 1 < i₄ →
    ¬ (l[i₁] < l[i₂ + 1] ∧ l[i₂ + 1] < l[i₂] ∧ l[i₂] < l[i₄])

def pCat : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => pCat n k + (k + 1) * (Finset.Icc (k + 1) n).sum (fun j => pCat n j)

def permToList {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (fun i : Fin n => (π i).val)

lemma permToList_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permToList π).length = n := by
  simp [permToList]

lemma permToList_get {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < (permToList π).length) :
    (permToList π)[i] = (π ⟨i, by simpa [permToList] using hi⟩).val := by
  simp [permToList]

lemma permToList_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permToList π).Perm (List.range n) := by
  have hnodup : (permToList π).Nodup := by
    rw [permToList, List.nodup_ofFn]
    intro a b hab
    exact π.injective (Fin.ext hab)
  have hmem : ∀ x, x ∈ permToList π ↔ x ∈ List.range n := by
    intro x
    simp only [permToList, List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact (π i).isLt
    · intro hx
      exact ⟨π.symm ⟨x, hx⟩, by simp⟩
  exact (List.perm_ext_iff_of_nodup hnodup List.nodup_range).2 hmem

lemma permToList_injective {n : ℕ} : Function.Injective (@permToList n) := by
  intro π₁ π₂ h
  ext i
  have h1 := congrArg (fun l => l[i.val]?) h
  simp only [permToList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at h1
  exact h1

lemma permToList_surjective {n : ℕ} (l : List ℕ) (hl : l.Perm (List.range n)) :
    ∃ π : Equiv.Perm (Fin n), permToList π = l := by
  have hlen : l.length = n := by simpa using hl.length_eq
  have hnodup : l.Nodup := hl.nodup_iff.2 List.nodup_range
  have hlt : ∀ i : Fin n, l[i.val]'(by omega) < n := by
    intro i
    have hm : l[i.val]'(by omega) ∈ List.range n := hl.subset (List.getElem_mem _)
    exact List.mem_range.1 hm
  let f : Fin n → Fin n := fun i => ⟨l[i.val]'(by omega), hlt i⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hv : l[a.val]'(by omega) = l[b.val]'(by omega) := congrArg Fin.val hab
    have hidx := (List.Nodup.getElem_inj_iff hnodup).1 hv
    exact Fin.ext hidx
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
  refine ⟨π, ?_⟩
  apply List.ext_getElem
  · simp [permToList, hlen]
  · intro i h1 h2
    simp [permToList, π, f]

lemma av2314_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ¬ ContainsVincularTwoThreeOneFour π ↔ Av2314List (permToList π) := by
  constructor
  · intro h i₁ i₃ i₄ h1 h3 h4 h13 h34 hval
    apply h
    have hi1 : i₁ < n := by rw [permToList_length] at h1; omega
    have hi2 : i₁ + 1 < n := by rw [permToList_length] at h1; omega
    have hi3 : i₃ < n := by rw [permToList_length] at h3; omega
    have hi4 : i₄ < n := by rw [permToList_length] at h4; omega
    refine ⟨⟨i₁, hi1⟩, ⟨i₁ + 1, hi2⟩, ⟨i₃, hi3⟩, ⟨i₄, hi4⟩, rfl, h13, h34, ?_, ?_, ?_⟩
    · simpa [permToList_get] using hval.1
    · simpa [permToList_get] using hval.2.1
    · simpa [permToList_get] using hval.2.2
  · intro h ⟨i₁, i₂, i₃, i₄, h12, h23, h34, hv1, hv2, hv3⟩
    have h1 : i₁.val + 1 < (permToList π).length := by rw [permToList_length]; omega
    have h3 : i₃.val < (permToList π).length := by rw [permToList_length]; exact i₃.isLt
    have h4 : i₄.val < (permToList π).length := by rw [permToList_length]; exact i₄.isLt
    apply h i₁.val i₃.val i₄.val h1 h3 h4 (by omega) h34
    have heq2 : (⟨i₁.val + 1, by rw [permToList_length] at h1; exact h1⟩ : Fin n) = i₂ := Fin.ext h12.symm
    refine ⟨?_, ?_, ?_⟩
    · simpa [permToList_get] using hv1
    · simpa [permToList_get, heq2] using hv2
    · simpa [permToList_get, heq2] using hv3

lemma av1234_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ¬ ContainsVincularOneTwoThreeFour π ↔ Av1234List (permToList π) := by
  constructor
  · intro h i₁ i₂ i₄ h1 h2 h4 h12 h24 hval
    apply h
    have hi1 : i₁ < n := by rw [permToList_length] at h1; omega
    have hi2 : i₂ < n := by rw [permToList_length] at h2; omega
    have hi3 : i₂ + 1 < n := by rw [permToList_length] at h2; omega
    have hi4 : i₄ < n := by rw [permToList_length] at h4; omega
    refine ⟨⟨i₁, hi1⟩, ⟨i₂, hi2⟩, ⟨i₂ + 1, hi3⟩, ⟨i₄, hi4⟩, h12, rfl, h24, ?_, ?_, ?_⟩
    · simpa [permToList_get] using hval.1
    · simpa [permToList_get] using hval.2.1
    · simpa [permToList_get] using hval.2.2
  · intro h ⟨i₁, i₂, i₃, i₄, h12, h23, h34, hv1, hv2, hv3⟩
    have h1 : i₁.val < (permToList π).length := by rw [permToList_length]; exact i₁.isLt
    have h2 : i₂.val + 1 < (permToList π).length := by rw [permToList_length]; omega
    have h4 : i₄.val < (permToList π).length := by rw [permToList_length]; exact i₄.isLt
    apply h i₁.val i₂.val i₄.val h1 h2 h4 h12 (by omega)
    have heq3 : (⟨i₂.val + 1, by rw [permToList_length] at h2; exact h2⟩ : Fin n) = i₃ := Fin.ext h23.symm
    refine ⟨?_, ?_, ?_⟩
    · simpa [permToList_get] using hv1
    · simpa [permToList_get, heq3] using hv2
    · simpa [permToList_get, heq3] using hv3

noncomputable def equivAv2314List (n : ℕ) :
    {π : Equiv.Perm (Fin n) // ¬ ContainsVincularTwoThreeOneFour π} ≃
      {l : List ℕ // l.Perm (List.range n) ∧ Av2314List l} :=
  Equiv.ofBijective
    (fun ⟨π, hπ⟩ => ⟨permToList π, permToList_perm π, (av2314_iff π).1 hπ⟩)
    ⟨fun ⟨π₁, _⟩ ⟨π₂, _⟩ h => Subtype.ext (permToList_injective (congrArg Subtype.val h)),
     fun ⟨l, hperm, hav⟩ => by
       obtain ⟨π, rfl⟩ := permToList_surjective l hperm
       exact ⟨⟨π, (av2314_iff π).2 hav⟩, rfl⟩⟩

noncomputable def equivAv1234List (n : ℕ) :
    {π : Equiv.Perm (Fin n) // ¬ ContainsVincularOneTwoThreeFour π} ≃
      {l : List ℕ // l.Perm (List.range n) ∧ Av1234List l} :=
  Equiv.ofBijective
    (fun ⟨π, hπ⟩ => ⟨permToList π, permToList_perm π, (av1234_iff π).1 hπ⟩)
    ⟨fun ⟨π₁, _⟩ ⟨π₂, _⟩ h => Subtype.ext (permToList_injective (congrArg Subtype.val h)),
     fun ⟨l, hperm, hav⟩ => by
       obtain ⟨π, rfl⟩ := permToList_surjective l hperm
       exact ⟨⟨π, (av1234_iff π).2 hav⟩, rfl⟩⟩

-- Piece A: Bijection Av1234List <-> Av1324List by reversing maximal interior runs

def isInterior (l : List ℕ) (j : ℕ) : Prop :=
  ∃ hj : j < l.length,
    (∃ i, ∃ hi : i < l.length, i < j ∧ l[i] < l[j]) ∧
    (∃ k, ∃ hk : k < l.length, j < k ∧ l[j] < l[k])

instance (l : List ℕ) (j : ℕ) : Decidable (isInterior l j) := by
  unfold isInterior
  infer_instance

lemma av1234_iff_interior (l : List ℕ) :
    Av1234List l ↔
      ∀ j, (hj : j + 1 < l.length) → isInterior l j → isInterior l (j + 1) →
        ¬ (l[j] < l[j + 1]) := by
  constructor
  · intro h j hj ⟨_, ⟨i, hi, hij, hlt1⟩, _⟩ ⟨_, _, ⟨k, hk, hjk, hlt2⟩⟩ hlt
    exact h i j k hi hj hk hij hjk ⟨hlt1, hlt, hlt2⟩
  · intro h i₁ i₂ i₄ h1 h2 h4 h12 h24 ⟨hv1, hv2, hv3⟩
    have hint1 : isInterior l i₂ :=
      ⟨by omega, ⟨i₁, h1, h12, hv1⟩, ⟨i₄, h4, by omega, lt_trans hv2 hv3⟩⟩
    have hint2 : isInterior l (i₂ + 1) :=
      ⟨h2, ⟨i₁, h1, by omega, lt_trans hv1 hv2⟩, ⟨i₄, h4, h24, hv3⟩⟩
    exact h i₂ h2 hint1 hint2 hv2

lemma av1324_iff_interior (l : List ℕ) :
    Av1324List l ↔
      ∀ j, (hj : j + 1 < l.length) → isInterior l j → isInterior l (j + 1) →
        ¬ (l[j + 1] < l[j]) := by
  constructor
  · intro h j hj ⟨_, _, ⟨k, hk, hjk, hlt2⟩⟩ ⟨_, ⟨i, hi, hij, hlt1⟩, _⟩ hlt
    have hi_lt : i < j := by
      by_contra hge
      have hij_eq : i = j := by omega
      subst hij_eq
      omega
    have hk_gt : j + 1 < k := by
      by_contra hle
      have hjk_eq : k = j + 1 := by omega
      subst hjk_eq
      omega
    exact h i j k hi hj hk hi_lt hk_gt ⟨hlt1, hlt, hlt2⟩
  · intro h i₁ i₂ i₄ h1 h2 h4 h12 h24 ⟨hv1, hv2, hv3⟩
    have hint1 : isInterior l i₂ :=
      ⟨by omega, ⟨i₁, h1, h12, lt_trans hv1 hv2⟩, ⟨i₄, h4, by omega, hv3⟩⟩
    have hint2 : isInterior l (i₂ + 1) :=
      ⟨h2, ⟨i₁, h1, by omega, hv1⟩, ⟨i₄, h4, h24, lt_trans hv2 hv3⟩⟩
    exact h i₂ h2 hint1 hint2 hv2

-- Split a list of (value, flag) into maximal true-runs and reverse each true-run
def flipTaggedAux : List (ℕ × Bool) → List ℕ → List ℕ
  | [], acc => acc
  | (x, true) :: rest, acc => flipTaggedAux rest (x :: acc)
  | (x, false) :: rest, acc => acc ++ x :: flipTaggedAux rest []

def flipInterior (l : List ℕ) : List ℕ :=
  flipTaggedAux (List.ofFn fun i : Fin l.length => (l[i.val], decide (isInterior l i.val))) []

-- Direct index-based run bounds for cleaner proofs!
def runLeft (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if p j then runLeft p j else j + 1

def runRightAux (p : ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j
  | fuel + 1, j => if j < n ∧ p j then runRightAux p n fuel (j + 1) else j

def runRight (p : ℕ → Bool) (n j : ℕ) : ℕ :=
  runRightAux p n (n - j) j

-- Mirror index inside the maximal true-run containing j
def mirrorIdx (p : ℕ → Bool) (n j : ℕ) : ℕ :=
  if p j then runLeft p j + runRight p n j - 1 - j else j

lemma runLeft_le (p : ℕ → Bool) (j : ℕ) : runLeft p j ≤ j := by
  induction j with
  | zero => simp [runLeft]
  | succ j ih =>
    simp only [runLeft]
    split_ifs <;> omega

lemma runLeft_true (p : ℕ → Bool) (j k : ℕ) (h1 : runLeft p j ≤ k) (h2 : k < j) : p k = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [runLeft] at h1
    split_ifs at h1 with h
    · by_cases hkj : k = j
      · simpa [hkj] using h
      · exact ih h1 (by omega)
    · omega

lemma runLeft_boundary (p : ℕ → Bool) (j : ℕ) (h : 0 < runLeft p j) : p (runLeft p j - 1) = false := by
  induction j with
  | zero => simp [runLeft] at h
  | succ j ih =>
    simp only [runLeft] at h ⊢
    split_ifs at h ⊢ with hp
    · exact ih h
    · simp [hp]

lemma runLeft_eq_of_true (p : ℕ → Bool) (j k : ℕ) (h1 : runLeft p j ≤ k) (h2 : k ≤ j) :
    runLeft p k = runLeft p j := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ j ih =>
    by_cases hkj : k = j + 1
    · subst hkj; rfl
    · simp only [runLeft] at h1 ⊢
      split_ifs at h1 ⊢ with hp
      · exact ih h1 (by omega)
      · omega

lemma runRightAux_spec (p : ℕ → Bool) (n : ℕ) :
    ∀ fuel j, j + fuel = n → j ≤ n →
      j ≤ runRightAux p n fuel j ∧
      runRightAux p n fuel j ≤ n ∧
      (∀ k, j ≤ k → k < runRightAux p n fuel j → p k = true) ∧
      (runRightAux p n fuel j < n → p (runRightAux p n fuel j) = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j hsum hj
    simp only [runRightAux]
    exact ⟨le_rfl, hj, fun k h1 h2 => by omega, fun h => by omega⟩
  | succ fuel ih =>
    intro j hsum hj
    simp only [runRightAux]
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := ih (j + 1) (by omega) (by omega)
      refine ⟨by omega, h2, ?_, h4⟩
      intro k hk1 hk2
      by_cases hkj : k = j
      · simpa [hkj] using h.2
      · exact h3 k (by omega) hk2
    · refine ⟨le_rfl, hj, fun k hk1 hk2 => by omega, ?_⟩
      intro hlt
      by_cases hp : p j = true
      · exact absurd ⟨hlt, hp⟩ h
      · simpa using hp

lemma runRight_ge (p : ℕ → Bool) (n j : ℕ) (hj : j ≤ n) : j ≤ runRight p n j :=
  (runRightAux_spec p n (n - j) j (by omega) hj).1

lemma runRight_le (p : ℕ → Bool) (n j : ℕ) (hj : j ≤ n) : runRight p n j ≤ n :=
  (runRightAux_spec p n (n - j) j (by omega) hj).2.1

lemma runRight_true (p : ℕ → Bool) (n j k : ℕ) (hj : j ≤ n)
    (h1 : j ≤ k) (h2 : k < runRight p n j) : p k = true :=
  (runRightAux_spec p n (n - j) j (by omega) hj).2.2.1 k h1 h2

lemma runRight_boundary (p : ℕ → Bool) (n j : ℕ) (hj : j ≤ n)
    (hlt : runRight p n j < n) : p (runRight p n j) = false :=
  (runRightAux_spec p n (n - j) j (by omega) hj).2.2.2 hlt

lemma runRight_gt_of_true (p : ℕ → Bool) (n j : ℕ) (hj : j < n) (hp : p j = true) :
    j < runRight p n j := by
  have hge := runRight_ge p n j (by omega)
  by_contra hle
  have heq : runRight p n j = j := by omega
  have hlt : runRight p n j < n := by omega
  have hbf := runRight_boundary p n j (by omega) hlt
  rw [heq] at hbf
  rw [hp] at hbf
  exact Bool.noConfusion hbf

lemma runRight_eq_of_true (p : ℕ → Bool) (n j k : ℕ) (hj : j ≤ n)
    (h1 : j ≤ k) (h2 : k < runRight p n j) :
    runRight p n k = runRight p n j := by
  have hkn : k ≤ n := le_trans (le_of_lt h2) (runRight_le p n j hj)
  have hle : runRight p n k ≤ runRight p n j := by
    by_contra hgt
    push_neg at hgt
    have hrj_lt : runRight p n j < n := lt_of_lt_of_le hgt (runRight_le p n k hkn)
    have hbf := runRight_boundary p n j hj hrj_lt
    have hbt := runRight_true p n k (runRight p n j) hkn (le_of_lt h2) hgt
    rw [hbf] at hbt
    exact Bool.noConfusion hbt
  have hge : runRight p n j ≤ runRight p n k := by
    by_contra hlt
    push_neg at hlt
    have hrk_lt : runRight p n k < n := lt_of_lt_of_le hlt (runRight_le p n j hj)
    have hbf := runRight_boundary p n k hkn hrk_lt
    have hbt := runRight_true p n j (runRight p n k) hj (le_trans h1 (runRight_ge p n k hkn)) hlt
    rw [hbf] at hbt
    exact Bool.noConfusion hbt
  omega

lemma runLeft_eq_of_in_run (p : ℕ → Bool) (n j k : ℕ) (hj : j < n) (hp : p j = true)
    (h1 : runLeft p j ≤ k) (h2 : k < runRight p n j) :
    runLeft p k = runLeft p j ∧ runRight p n k = runRight p n j ∧ p k = true := by
  have hpk : p k = true := by
    by_cases hkj : k < j
    · exact runLeft_true p j k h1 hkj
    · exact runRight_true p n j k (by omega) (by omega) h2
  have hL : runLeft p k = runLeft p j := by
    by_cases hkj : k ≤ j
    · exact runLeft_eq_of_true p j k h1 hkj
    · have hjk : j ≤ k := by omega
      have hLk : runLeft p k ≤ j := by
        by_contra hgt
        push_neg at hgt
        have hpos : 0 < runLeft p k := by omega
        have hbf := runLeft_boundary p k hpos
        have hle1 : j ≤ runLeft p k - 1 := by omega
        have hlt2 : runLeft p k - 1 < runRight p n j := by
          have := runLeft_le p k; omega
        have hbt := runRight_true p n j (runLeft p k - 1) (by omega) hle1 hlt2
        rw [hbf] at hbt
        exact Bool.noConfusion hbt
      exact (runLeft_eq_of_true p k j hLk hjk).symm
  have hR : runRight p n k = runRight p n j := by
    by_cases hkj : j ≤ k
    · exact runRight_eq_of_true p n j k (by omega) hkj h2
    · have hjk : k ≤ j := by omega
      have hkn : k ≤ n := by omega
      have hRk : j < runRight p n k := by
        by_contra hle
        push_neg at hle
        have hrk_lt : runRight p n k < n := by omega
        have hbf := runRight_boundary p n k hkn hrk_lt
        have hrk_ge := runRight_ge p n k hkn
        by_cases heq : runRight p n k = j
        · rw [heq, hp] at hbf; exact Bool.noConfusion hbf
        · have hbt := runLeft_true p j (runRight p n k) (le_trans h1 hrk_ge) (by omega)
          rw [hbf] at hbt; exact Bool.noConfusion hbt
      exact (runRight_eq_of_true p n k j hkn hjk hRk).symm
  exact ⟨hL, hR, hpk⟩

lemma mirrorIdx_lt (p : ℕ → Bool) (n j : ℕ) (hj : j < n) : mirrorIdx p n j < n := by
  unfold mirrorIdx
  split_ifs with hp
  · have hL := runLeft_le p j
    have hR_gt := runRight_gt_of_true p n j hj hp
    have hR_le := runRight_le p n j (by omega)
    omega
  · exact hj

lemma mirrorIdx_invol (p : ℕ → Bool) (n j : ℕ) (hj : j < n) :
    mirrorIdx p n (mirrorIdx p n j) = j := by
  by_cases hp : p j = true
  · have hL := runLeft_le p j
    have hR_gt := runRight_gt_of_true p n j hj hp
    set k := runLeft p j + runRight p n j - 1 - j
    have hmj : mirrorIdx p n j = k := by simp [mirrorIdx, hp, k]
    rw [hmj]
    have hk1 : runLeft p j ≤ k := by omega
    have hk2 : k < runRight p n j := by omega
    obtain ⟨hLk, hRk, hpk⟩ := runLeft_eq_of_in_run p n j k hj hp hk1 hk2
    simp only [mirrorIdx, hpk, ↓reduceIte, hLk, hRk]
    omega
  · simp [mirrorIdx, hp]

lemma mirrorIdx_same_side_of_false (p : ℕ → Bool) (n i j : ℕ)
    (hi : i < n) (hj : j < n) (hf : p j = false) :
    (mirrorIdx p n i < j ↔ i < j) ∧ (j < mirrorIdx p n i ↔ j < i) := by
  unfold mirrorIdx
  split_ifs with hp
  · have hL := runLeft_le p i
    have hR_gt := runRight_gt_of_true p n i hi hp
    have hnot : ¬ (runLeft p i ≤ j ∧ j < runRight p n i) := by
      rintro ⟨h1, h2⟩
      obtain ⟨_, _, hbt⟩ := runLeft_eq_of_in_run p n i j hi hp h1 h2
      rw [hf] at hbt
      exact Bool.noConfusion hbt
    constructor <;> omega
  · exact ⟨Iff.rfl, Iff.rfl⟩

-- Clean index-based interior flip!
def flipInt (l : List ℕ) : List ℕ :=
  let p : ℕ → Bool := fun j => decide (isInterior l j)
  List.ofFn fun j : Fin l.length => l[mirrorIdx p l.length j.val]'(mirrorIdx_lt p l.length j.val j.isLt)

lemma flipInt_length (l : List ℕ) : (flipInt l).length = l.length := by
  simp [flipInt]

lemma flipInt_get (l : List ℕ) (j : ℕ) (hj : j < (flipInt l).length) :
    (flipInt l)[j] =
      l[mirrorIdx (fun i => decide (isInterior l i)) l.length j]'(mirrorIdx_lt _ _ _ (by simpa [flipInt] using hj)) := by
  simp [flipInt]

lemma flipInt_perm (l : List ℕ) : (flipInt l).Perm l := by
  let p : ℕ → Bool := fun j => decide (isInterior l j)
  let σ : Equiv.Perm (Fin l.length) :=
    { toFun := fun j => ⟨mirrorIdx p l.length j.val, mirrorIdx_lt p l.length j.val j.isLt⟩
      invFun := fun j => ⟨mirrorIdx p l.length j.val, mirrorIdx_lt p l.length j.val j.isLt⟩
      left_inv := fun j => Fin.ext (mirrorIdx_invol p l.length j.val j.isLt)
      right_inv := fun j => Fin.ext (mirrorIdx_invol p l.length j.val j.isLt) }
  have h1 : flipInt l = List.ofFn (fun j : Fin l.length => l[(σ j).val]'(σ j).isLt) := rfl
  have h2 : l = List.ofFn (fun j : Fin l.length => l[j.val]'j.isLt) := List.ofFn_getElem.symm
  rw [h1]
  conv_rhs => rw [h2]
  exact Equiv.Perm.ofFn_comp_perm σ (fun j : Fin l.length => l[j.val]'j.isLt)

lemma flipInt_isInterior (l : List ℕ) (j : ℕ) :
    isInterior (flipInt l) j ↔ isInterior l j := by
  let p : ℕ → Bool := fun i => decide (isInterior l i)
  have hlen : (flipInt l).length = l.length := flipInt_length l
  by_cases hj : j < l.length
  · by_cases hp : p j = true
    · -- j is in a true-run [L, R) of l; min of run has smaller element < L, max has larger element >= R
      have hj_int : isInterior l j := of_decide_eq_true hp
      refine ⟨fun _ => hj_int, fun _ => ?_⟩
      set L := runLeft p j
      set R := runRight p l.length j
      have hLj : L ≤ j := runLeft_le p j
      have hRj : j < R := runRight_gt_of_true p l.length j hj hp
      have hRn : R ≤ l.length := runRight_le p l.length j (by omega)
      -- Every element in [L, R) is mapped to [L, R)
      have hmir_in : L ≤ mirrorIdx p l.length j ∧ mirrorIdx p l.length j < R := by
        simp only [mirrorIdx, hp, ↓reduceIte]; omega
      -- Find min element in [L, R)
      have hne : (Finset.Ico L R).Nonempty := ⟨j, Finset.mem_Ico.2 ⟨hLj, hRj⟩⟩
      obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (Finset.Ico L R)
        (fun x => l.getD x 0) hne
      have hm_lt : m < l.length := lt_of_lt_of_le (Finset.mem_Ico.1 hm_mem).2 hRn
      have hm_true : p m = true :=
        (runLeft_eq_of_in_run p l.length j m hj hp (Finset.mem_Ico.1 hm_mem).1 (Finset.mem_Ico.1 hm_mem).2).2.2
      obtain ⟨_, ⟨i, hi, him, hlt_im⟩, _⟩ := of_decide_eq_true hm_true
      have hi_lt_L : i < L := by
        by_contra hge
        have hi_mem : i ∈ Finset.Ico L R := Finset.mem_Ico.2 ⟨by omega, lt_trans him (Finset.mem_Ico.1 hm_mem).2⟩
        have hle := hm_min i hi_mem
        simp only [List.getD_eq_getElem _ _ hm_lt, List.getD_eq_getElem _ _ hi] at hle
        omega
      have hi_mir_lt : mirrorIdx p l.length i < L := by
        have hLpos : 0 < L := by omega
        have hLfalse := runLeft_boundary p j hLpos
        by_cases hpi : p i = true
        · have hnot : ¬ (runLeft p i ≤ L - 1 ∧ L - 1 < runRight p l.length i) := by
            rintro ⟨h1, h2⟩
            have := (runLeft_eq_of_in_run p l.length i (L - 1) hi hpi h1 h2).2.2
            rw [hLfalse] at this; exact Bool.noConfusion this
          have hRi_gt := runRight_gt_of_true p l.length i hi hpi
          have hLi_le := runLeft_le p i
          simp only [mirrorIdx, hpi, ↓reduceIte]
          omega
        · simp only [mirrorIdx, hpi, ↓reduceIte]; exact hi_lt_L
      -- Find max element in [L, R)
      obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image (Finset.Ico L R)
        (fun x => l.getD x 0) hne
      have hM_lt : M < l.length := lt_of_lt_of_le (Finset.mem_Ico.1 hM_mem).2 hRn
      have hM_true : p M = true :=
        (runLeft_eq_of_in_run p l.length j M hj hp (Finset.mem_Ico.1 hM_mem).1 (Finset.mem_Ico.1 hM_mem).2).2.2
      obtain ⟨_, _, ⟨k, hk, hMk, hlt_Mk⟩⟩ := of_decide_eq_true hM_true
      have hk_ge_R : R ≤ k := by
        by_contra hlt
        have hk_mem : k ∈ Finset.Ico L R := Finset.mem_Ico.2 ⟨le_trans (Finset.mem_Ico.1 hM_mem).1 (le_of_lt hMk), by omega⟩
        have hge := hM_max k hk_mem
        simp only [List.getD_eq_getElem _ _ hM_lt, List.getD_eq_getElem _ _ hk] at hge
        omega
      have hk_mir_ge : R ≤ mirrorIdx p l.length k := by
        have hRlt : R < l.length := lt_of_le_of_lt hk_ge_R hk
        have hRfalse := runRight_boundary p l.length j (by omega) hRlt
        by_cases hpk : p k = true
        · have hnot : ¬ (runLeft p k ≤ R ∧ R < runRight p l.length k) := by
            rintro ⟨h1, h2⟩
            have := (runLeft_eq_of_in_run p l.length k R hk hpk h1 h2).2.2
            rw [hRfalse] at this; exact Bool.noConfusion this
          have hRk_gt := runRight_gt_of_true p l.length k hk hpk
          have hLk_le := runLeft_le p k
          simp only [mirrorIdx, hpk, ↓reduceIte]
          omega
        · simp only [mirrorIdx, hpk, ↓reduceIte]; exact hk_ge_R
      have hmir_mem : mirrorIdx p l.length j ∈ Finset.Ico L R := Finset.mem_Ico.2 hmir_in
      have hmin_le : l[m] ≤ l[mirrorIdx p l.length j]'(mirrorIdx_lt p l.length j hj) := by
        have := hm_min (mirrorIdx p l.length j) hmir_mem
        rwa [List.getD_eq_getElem _ _ hm_lt, List.getD_eq_getElem _ _ (mirrorIdx_lt p l.length j hj)] at this
      have hmax_ge : l[mirrorIdx p l.length j]'(mirrorIdx_lt p l.length j hj) ≤ l[M] := by
        have := hM_max (mirrorIdx p l.length j) hmir_mem
        rwa [List.getD_eq_getElem _ _ hM_lt, List.getD_eq_getElem _ _ (mirrorIdx_lt p l.length j hj)] at this
      refine ⟨by rw [hlen]; exact hj, ?_, ?_⟩
      · refine ⟨mirrorIdx p l.length i, by rw [hlen]; exact mirrorIdx_lt p l.length i hi, by omega, ?_⟩
        rw [flipInt_get, flipInt_get]
        have hmi : mirrorIdx p l.length (mirrorIdx p l.length i) = i := mirrorIdx_invol p l.length i hi
        have h1 : l[mirrorIdx p l.length (mirrorIdx p l.length i)]'(mirrorIdx_lt p l.length _ (mirrorIdx_lt p l.length i hi)) = l[i]'hi := by
          congr 1
        change l[mirrorIdx p l.length (mirrorIdx p l.length i)]'_ < l[mirrorIdx p l.length j]'_
        rw [h1]
        exact lt_of_lt_of_le hlt_im hmin_le
      · refine ⟨mirrorIdx p l.length k, by rw [hlen]; exact mirrorIdx_lt p l.length k hk, by omega, ?_⟩
        rw [flipInt_get, flipInt_get]
        have hmk : mirrorIdx p l.length (mirrorIdx p l.length k) = k := mirrorIdx_invol p l.length k hk
        have h1 : l[mirrorIdx p l.length (mirrorIdx p l.length k)]'(mirrorIdx_lt p l.length _ (mirrorIdx_lt p l.length k hk)) = l[k]'hk := by
          congr 1
        change l[mirrorIdx p l.length j]'_ < l[mirrorIdx p l.length (mirrorIdx p l.length k)]'_
        rw [h1]
        exact lt_of_le_of_lt hmax_ge hlt_Mk
    · -- j is NOT interior in l: p j = false, so flipInt[j] = l[j] and left/right multisets are preserved
      have hp_false : p j = false := Bool.eq_false_iff.2 hp
      have hj_not : ¬ isInterior l j := of_decide_eq_false hp_false
      refine ⟨fun h => ?_, fun h => absurd h hj_not⟩
      exfalso
      apply hj_not
      obtain ⟨_, ⟨i', hi', hi'j, hlt1⟩, ⟨k', hk', hjk', hlt2⟩⟩ := h
      have hi'_lt : i' < l.length := by rwa [hlen] at hi'
      have hk'_lt : k' < l.length := by rwa [hlen] at hk'
      rw [flipInt_get, flipInt_get] at hlt1 hlt2
      have hmir_j : mirrorIdx p l.length j = j := by simp [mirrorIdx, hp_false]
      have hlj : l[mirrorIdx p l.length j]'(mirrorIdx_lt p l.length j hj) = l[j]'hj := by congr 1
      change l[mirrorIdx p l.length i']'_ < l[mirrorIdx p l.length j]'_ at hlt1
      change l[mirrorIdx p l.length j]'_ < l[mirrorIdx p l.length k']'_ at hlt2
      rw [hlj] at hlt1 hlt2
      have hi_side := (mirrorIdx_same_side_of_false p l.length i' j hi'_lt hj hp_false).1.2 hi'j
      have hk_side := (mirrorIdx_same_side_of_false p l.length k' j hk'_lt hj hp_false).2.2 hjk'
      exact ⟨hj, ⟨mirrorIdx p l.length i', mirrorIdx_lt p l.length i' hi'_lt, hi_side, hlt1⟩,
        ⟨mirrorIdx p l.length k', mirrorIdx_lt p l.length k' hk'_lt, hk_side, hlt2⟩⟩
  · constructor
    · rintro ⟨h, _⟩; rw [hlen] at h; exact absurd h hj
    · rintro ⟨h, _⟩; exact absurd h hj

lemma flipInt_invol (l : List ℕ) : flipInt (flipInt l) = l := by
  apply List.ext_getElem
  · simp [flipInt_length]
  · intro j h1 h2
    have hp_eq : (fun i => decide (isInterior (flipInt l) i)) = (fun i => decide (isInterior l i)) := by
      funext i; exact decide_eq_decide.2 (flipInt_isInterior l i)
    rw [flipInt_get, flipInt_get]
    simp only [hp_eq, flipInt_length]
    simp only [mirrorIdx_invol _ _ j h2]

lemma flipInt_maps_1234_to_1324 (l : List ℕ) (h : Av1234List l) : Av1324List (flipInt l) := by
  rw [av1324_iff_interior]
  intro j hj hint1 hint2 hlt
  have hlen : (flipInt l).length = l.length := flipInt_length l
  have hj' : j + 1 < l.length := by rwa [hlen] at hj
  have hint1' : isInterior l j := (flipInt_isInterior l j).1 hint1
  have hint2' : isInterior l (j + 1) := (flipInt_isInterior l (j + 1)).1 hint2
  let p : ℕ → Bool := fun i => decide (isInterior l i)
  have hp1 : p j = true := decide_eq_true hint1'
  have hp2 : p (j + 1) = true := decide_eq_true hint2'
  have hR1 : j + 1 < runRight p l.length j := by
    have hgt := runRight_gt_of_true p l.length j (by omega) hp1
    by_contra hle
    have heq : runRight p l.length j = j + 1 := by omega
    have hbf := runRight_boundary p l.length j (by omega) (by omega)
    rw [heq, hp2] at hbf; exact Bool.noConfusion hbf
  obtain ⟨hLeq, hReq, _⟩ := runLeft_eq_of_in_run p l.length j (j + 1) (by omega) hp1
    (le_trans (runLeft_le p j) (by omega)) hR1
  set k := mirrorIdx p l.length (j + 1)
  have hk_eq : mirrorIdx p l.length j = k + 1 := by
    simp only [k, mirrorIdx, hp1, hp2, ↓reduceIte, hLeq, hReq]
    have := runLeft_le p j
    omega
  have hk_lt : k + 1 < l.length := by
    rw [← hk_eq]; exact mirrorIdx_lt p l.length j (by omega)
  have hk_in : runLeft p j ≤ k ∧ k < runRight p l.length j := by
    simp only [k, mirrorIdx, hp2, ↓reduceIte, hLeq, hReq]
    have := runLeft_le p j; omega
  have hk1_in : runLeft p j ≤ k + 1 ∧ k + 1 < runRight p l.length j := by
    rw [← hk_eq]
    simp only [mirrorIdx, hp1, ↓reduceIte]
    have := runLeft_le p j; omega
  have hint_k : isInterior l k :=
    of_decide_eq_true (runLeft_eq_of_in_run p l.length j k (by omega) hp1 hk_in.1 hk_in.2).2.2
  have hint_k1 : isInterior l (k + 1) :=
    of_decide_eq_true (runLeft_eq_of_in_run p l.length j (k + 1) (by omega) hp1 hk1_in.1 hk1_in.2).2.2
  rw [flipInt_get, flipInt_get] at hlt
  have hlt' : l[k]'(by omega) < l[k + 1]'hk_lt := by
    convert hlt using 2
    exact hk_eq.symm
  exact (av1234_iff_interior l).1 h k hk_lt hint_k hint_k1 hlt'

lemma flipInt_maps_1324_to_1234 (l : List ℕ) (h : Av1324List l) : Av1234List (flipInt l) := by
  rw [av1234_iff_interior]
  intro j hj hint1 hint2 hlt
  have hlen : (flipInt l).length = l.length := flipInt_length l
  have hj' : j + 1 < l.length := by rwa [hlen] at hj
  have hint1' : isInterior l j := (flipInt_isInterior l j).1 hint1
  have hint2' : isInterior l (j + 1) := (flipInt_isInterior l (j + 1)).1 hint2
  let p : ℕ → Bool := fun i => decide (isInterior l i)
  have hp1 : p j = true := decide_eq_true hint1'
  have hp2 : p (j + 1) = true := decide_eq_true hint2'
  have hR1 : j + 1 < runRight p l.length j := by
    have hgt := runRight_gt_of_true p l.length j (by omega) hp1
    by_contra hle
    have heq : runRight p l.length j = j + 1 := by omega
    have hbf := runRight_boundary p l.length j (by omega) (by omega)
    rw [heq, hp2] at hbf; exact Bool.noConfusion hbf
  obtain ⟨hLeq, hReq, _⟩ := runLeft_eq_of_in_run p l.length j (j + 1) (by omega) hp1
    (le_trans (runLeft_le p j) (by omega)) hR1
  set k := mirrorIdx p l.length (j + 1)
  have hk_eq : mirrorIdx p l.length j = k + 1 := by
    simp only [k, mirrorIdx, hp1, hp2, ↓reduceIte, hLeq, hReq]
    have := runLeft_le p j; omega
  have hk_lt : k + 1 < l.length := by
    rw [← hk_eq]; exact mirrorIdx_lt p l.length j (by omega)
  have hk_in : runLeft p j ≤ k ∧ k < runRight p l.length j := by
    simp only [k, mirrorIdx, hp2, ↓reduceIte, hLeq, hReq]
    have := runLeft_le p j; omega
  have hk1_in : runLeft p j ≤ k + 1 ∧ k + 1 < runRight p l.length j := by
    rw [← hk_eq]
    simp only [mirrorIdx, hp1, ↓reduceIte]
    have := runLeft_le p j; omega
  have hint_k : isInterior l k :=
    of_decide_eq_true (runLeft_eq_of_in_run p l.length j k (by omega) hp1 hk_in.1 hk_in.2).2.2
  have hint_k1 : isInterior l (k + 1) :=
    of_decide_eq_true (runLeft_eq_of_in_run p l.length j (k + 1) (by omega) hp1 hk1_in.1 hk1_in.2).2.2
  rw [flipInt_get, flipInt_get] at hlt
  have hlt' : l[k + 1]'hk_lt < l[k]'(by omega) := by
    convert hlt using 2
    exact hk_eq.symm
  exact (av1324_iff_interior l).1 h k hk_lt hint_k hint_k1 hlt'

def equivAv1234_Av1324 (n : ℕ) :
    {l : List ℕ // l.Perm (List.range n) ∧ Av1234List l} ≃
      {l : List ℕ // l.Perm (List.range n) ∧ Av1324List l} where
  toFun := fun ⟨l, hperm, hav⟩ => ⟨flipInt l, (flipInt_perm l).trans hperm, flipInt_maps_1234_to_1324 l hav⟩
  invFun := fun ⟨l, hperm, hav⟩ => ⟨flipInt l, (flipInt_perm l).trans hperm, flipInt_maps_1324_to_1234 l hav⟩
  left_inv := fun ⟨l, _, _⟩ => Subtype.ext (flipInt_invol l)
  right_inv := fun ⟨l, _, _⟩ => Subtype.ext (flipInt_invol l)

-- Piece B: Cervetti's ECO reduction for Av(1-32-4)

def Av1324B (l : List ℕ) : Prop :=
  ∀ i₁ i₂ i₄ : ℕ, (h1 : i₁ < l.length) → (h2 : i₂ + 1 < l.length) → (h4 : i₄ < l.length) →
    i₁ < i₂ → i₂ + 1 < i₄ →
    ¬ (l[i₁] < l[i₂ + 1] ∧ l[i₂ + 1] < l[i₂] ∧ l[i₂] < l[i₄])

def pCatB : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => pCatB n k + (k + 1) * (Finset.Icc (k + 1) n).sum (fun j => pCatB n j)

abbrev Seg := ℕ × List (List ℕ)
abbrev Segs := List Seg

def flattenSeg (s : Seg) : List ℕ := s.1 :: s.2.flatten
def flattenSegs (ss : Segs) : List ℕ := ss.flatMap flattenSeg

lemma flattenSegs_cons (s : Seg) (rest : Segs) : flattenSegs (s :: rest) = flattenSeg s ++ flattenSegs rest := rfl

def blocksValid (m : ℕ) (bs : List (List ℕ)) : Prop :=
  ∀ b ∈ bs, b ≠ [] ∧ b.Pairwise (· < ·) ∧ ∀ x ∈ b, m < x

-- Every non-last block in segment i has its last element strictly greater than
-- all elements in later blocks of segment i and all elements in later segments.
def segsDom : Segs → Prop
  | [] => True
  | s :: rest =>
    (∀ j, (hj : j + 1 < s.2.length) →
      ∀ mx, (s.2[j]).getLast? = some mx →
        (∀ b₂ ∈ s.2.drop (j + 1), ∀ x ∈ b₂, x < mx) ∧
        (∀ x ∈ flattenSegs rest, x < mx)) ∧
    segsDom rest

def IsValidSegs (n : ℕ) (ss : Segs) : Prop :=
  (flattenSegs ss).Perm (List.range n) ∧
  (ss.map Prod.fst).Pairwise (· > ·) ∧
  (∀ s ∈ ss, blocksValid s.1 s.2) ∧
  segsDom ss

-- Helper: elements of flattenSeg s are >= s.1
lemma flattenSeg_ge (s : Seg) (h : blocksValid s.1 s.2) :
    ∀ x ∈ flattenSeg s, s.1 ≤ x := by
  intro x hx
  simp only [flattenSeg, List.mem_cons, List.mem_flatten] at hx
  rcases hx with rfl | ⟨b, hb, hxb⟩
  · exact le_rfl
  · exact le_of_lt ((h b hb).2.2 x hxb)

lemma flattenSeg_tail_gt (s : Seg) (h : blocksValid s.1 s.2) :
    ∀ x ∈ s.2.flatten, s.1 < x := by
  intro x hx
  rw [List.mem_flatten] at hx
  obtain ⟨b, hb, hxb⟩ := hx
  exact (h b hb).2.2 x hxb

-- Injectivity of splitting a list of nonempty increasing blocks with strict descents at boundaries
lemma blocks_flatten_inj :
    ∀ (bs₁ bs₂ : List (List ℕ)),
      (∀ b ∈ bs₁, b ≠ [] ∧ b.Pairwise (· < ·)) →
      (∀ b ∈ bs₂, b ≠ [] ∧ b.Pairwise (· < ·)) →
      (∀ j, (hj : j + 1 < bs₁.length) → ∀ mx hd, bs₁[j].getLast? = some mx → bs₁[j + 1].head? = some hd → hd < mx) →
      (∀ j, (hj : j + 1 < bs₂.length) → ∀ mx hd, bs₂[j].getLast? = some mx → bs₂[j + 1].head? = some hd → hd < mx) →
      bs₁.flatten = bs₂.flatten → bs₁ = bs₂ := by
  intro bs₁
  induction bs₁ with
  | nil =>
    intro bs₂ _ h2 _ _ hfl
    cases bs₂ with
    | nil => rfl
    | cons b₂ rest₂ =>
      simp only [List.flatten_nil, List.flatten_cons] at hfl
      have hne := (h2 b₂ List.mem_cons_self).1
      cases b₂ with
      | nil => exact absurd rfl hne
      | cons x xs => simp at hfl
  | cons b₁ rest₁ ih =>
    intro bs₂ h1 h2 hd1 hd2 hfl
    cases bs₂ with
    | nil =>
      simp only [List.flatten_nil, List.flatten_cons] at hfl
      have hne := (h1 b₁ List.mem_cons_self).1
      cases b₁ with
      | nil => exact absurd rfl hne
      | cons x xs => simp at hfl
    | cons b₂ rest₂ =>
      -- Show b₁.length = b₂.length, hence b₁ = b₂ and rest₁.flatten = rest₂.flatten
      simp only [List.flatten_cons] at hfl
      have hlen_eq : b₁.length = b₂.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- b₁ is a strict prefix of b₂, so rest₁ must be nonempty and its first element is > b₁.getLast (from b₂ increasing)
          -- contradicting hd1!
          have hne1 : b₁ ≠ [] := (h1 b₁ List.mem_cons_self).1
          have hpos1 : 0 < b₁.length := List.length_pos_iff.2 hne1
          have hrest1_ne : rest₁ ≠ [] := by
            intro hnil; subst hnil; simp at hfl
            have := congrArg List.length hfl; simp at this; omega
          cases rest₁ with
          | nil => exact absurd rfl hrest1_ne
          | cons r₁ rs₁ =>
            have hr1_ne : r₁ ≠ [] := (h1 r₁ (List.mem_cons_of_mem _ List.mem_cons_self)).1
            cases r₁ with
            | nil => exact absurd rfl hr1_ne
            | cons y ys =>
              have hget1 := congrArg (fun l => l[b₁.length - 1]?) hfl
              have hget2 := congrArg (fun l => l[b₁.length]?) hfl
              rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at hget1
              rw [List.getElem?_append_right (by omega), Nat.sub_self] at hget2
              rw [List.getElem?_append_left (by omega)] at hget2
              simp only [List.flatten_cons, List.cons_append, List.getElem?_cons_zero] at hget2
              have hpw2 := (h2 b₂ List.mem_cons_self).2
              have hb2_lt : b₂[b₁.length - 1]'(by omega) < b₂[b₁.length]'hlt :=
                List.pairwise_iff_getElem.1 hpw2 (b₁.length - 1) b₁.length (by omega) hlt (by omega)
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget1
              rw [List.getElem?_eq_getElem hlt] at hget2
              have heq1 : b₁[b₁.length - 1]'(by omega) = b₂[b₁.length - 1]'(by omega) := Option.some.inj hget1
              have heq2 : y = b₂[b₁.length]'hlt := Option.some.inj hget2
              have hdesc := hd1 0 (by simp) (b₁[b₁.length - 1]'(by omega)) y
                (by rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem (Nat.sub_lt hpos1 Nat.one_pos))
                rfl
              rw [← heq1, ← heq2] at hb2_lt
              exact Nat.lt_asymm hdesc hb2_lt
        · -- symmetric: b₂ is a strict prefix of b₁
          have hne2 : b₂ ≠ [] := (h2 b₂ List.mem_cons_self).1
          have hpos2 : 0 < b₂.length := List.length_pos_iff.2 hne2
          have hrest2_ne : rest₂ ≠ [] := by
            intro hnil; subst hnil; simp at hfl
            have := congrArg List.length hfl; simp at this; omega
          cases rest₂ with
          | nil => exact absurd rfl hrest2_ne
          | cons r₂ rs₂ =>
            have hr2_ne : r₂ ≠ [] := (h2 r₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
            cases r₂ with
            | nil => exact absurd rfl hr2_ne
            | cons y ys =>
              have hget1 := congrArg (fun l => l[b₂.length - 1]?) hfl
              have hget2 := congrArg (fun l => l[b₂.length]?) hfl
              rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at hget1
              rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), Nat.sub_self] at hget2
              simp only [List.flatten_cons, List.cons_append, List.getElem?_cons_zero] at hget2
              have hpw1 := (h1 b₁ List.mem_cons_self).2
              have hb1_lt : b₁[b₂.length - 1]'(by omega) < b₁[b₂.length]'hgt :=
                List.pairwise_iff_getElem.1 hpw1 (b₂.length - 1) b₂.length (by omega) hgt (by omega)
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget1
              rw [List.getElem?_eq_getElem hgt] at hget2
              have heq1 : b₁[b₂.length - 1]'(by omega) = b₂[b₂.length - 1]'(by omega) := Option.some.inj hget1
              have heq2 : b₁[b₂.length]'hgt = y := Option.some.inj hget2
              have hdesc := hd2 0 (by simp) (b₂[b₂.length - 1]'(by omega)) y
                (by rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem (Nat.sub_lt hpos2 Nat.one_pos))
                rfl
              rw [heq1, heq2] at hb1_lt
              exact Nat.lt_asymm hdesc hb1_lt
      obtain ⟨hb_eq, hrest_eq⟩ := List.append_inj hfl hlen_eq
      subst hb_eq
      congr 1
      exact ih rest₂
        (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
        (fun b hb => h2 b (List.mem_cons_of_mem _ hb))
        (fun j hj => hd1 (j + 1) (by simpa using hj))
        (fun j hj => hd2 (j + 1) (by simpa using hj))
        hrest_eq

-- Injectivity of flattenSegs on IsValidSegs n
lemma flattenSegs_injOn (n : ℕ) : Set.InjOn flattenSegs {ss | IsValidSegs n ss} := by
  intro ss₁ h₁ ss₂ h₂ hfl
  have haux : ∀ (a b : Segs),
      (a.map Prod.fst).Pairwise (· > ·) →
      (b.map Prod.fst).Pairwise (· > ·) →
      (∀ s ∈ a, blocksValid s.1 s.2) →
      (∀ s ∈ b, blocksValid s.1 s.2) →
      segsDom a → segsDom b →
      flattenSegs a = flattenSegs b → a = b := by
    intro a
    induction a with
    | nil =>
      intro b _ _ _ _ _ _ h
      cases b with
      | nil => rfl
      | cons s bs => simp [flattenSegs, flattenSeg] at h
    | cons s₁ rest₁ ih =>
      intro b hpa hpb hva hvb hda hdb h
      cases b with
      | nil => simp [flattenSegs, flattenSeg] at h
      | cons s₂ rest₂ =>
        simp only [flattenSegs, List.flatMap_cons, flattenSeg, List.cons_append, List.cons.injEq] at h
        obtain ⟨hm_eq, htail⟩ := h
        have hlen_eq : s₁.2.flatten.length = s₂.2.flatten.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · -- rest₁ must be nonempty and its head m' < s₁.1 = s₂.1, but m' lies inside s₂.2.flatten (> s₂.1)
            cases rest₁ with
            | nil =>
              simp only [List.flatMap_nil, List.append_nil] at htail
              have := congrArg List.length htail; simp only [List.length_append] at this; omega
            | cons r₁ rs₁ =>
              have hget := congrArg (fun l => l[s₁.2.flatten.length]?) htail
              rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_append_left hlt] at hget
              simp only [List.flatMap_cons, flattenSeg, List.cons_append, List.getElem?_cons_zero] at hget
              have hmem : r₁.1 ∈ s₂.2.flatten := List.mem_of_getElem? hget.symm
              have hgt_m := flattenSeg_tail_gt s₂ (hvb s₂ List.mem_cons_self) r₁.1 hmem
              have hlt_m : s₁.1 > r₁.1 := (List.pairwise_cons.1 hpa).1 r₁.1 (by simp)
              omega
          · cases rest₂ with
            | nil =>
              simp only [List.flatMap_nil, List.append_nil] at htail
              have := congrArg List.length htail; simp only [List.length_append] at this; omega
            | cons r₂ rs₂ =>
              have hget := congrArg (fun l => l[s₂.2.flatten.length]?) htail
              rw [List.getElem?_append_left hgt, List.getElem?_append_right le_rfl, Nat.sub_self] at hget
              simp only [List.flatMap_cons, flattenSeg, List.cons_append, List.getElem?_cons_zero] at hget
              have hmem : r₂.1 ∈ s₁.2.flatten := List.mem_of_getElem? hget
              have hgt_m := flattenSeg_tail_gt s₁ (hva s₁ List.mem_cons_self) r₂.1 hmem
              have hlt_m : s₂.1 > r₂.1 := (List.pairwise_cons.1 hpb).1 r₂.1 (by simp)
              omega
        obtain ⟨hflat_eq, hrest_eq⟩ := List.append_inj htail hlen_eq
        have hbs_eq : s₁.2 = s₂.2 := by
          apply blocks_flatten_inj s₁.2 s₂.2
          · intro b hb; exact ⟨(hva s₁ List.mem_cons_self b hb).1, (hva s₁ List.mem_cons_self b hb).2.1⟩
          · intro b hb; exact ⟨(hvb s₂ List.mem_cons_self b hb).1, (hvb s₂ List.mem_cons_self b hb).2.1⟩
          · intro j hj mx hd hmx hhd
            have hdom := hda.1 j hj mx hmx
            have hb2_mem : s₁.2[j + 1] ∈ s₁.2.drop (j + 1) := by
              rw [List.mem_iff_getElem]
              exact ⟨0, by simp; omega, by simp⟩
            exact hdom.1 _ hb2_mem hd (List.mem_of_head? hhd)
          · intro j hj mx hd hmx hhd
            have hdom := hdb.1 j hj mx hmx
            have hb2_mem : s₂.2[j + 1] ∈ s₂.2.drop (j + 1) := by
              rw [List.mem_iff_getElem]
              exact ⟨0, by simp; omega, by simp⟩
            exact hdom.1 _ hb2_mem hd (List.mem_of_head? hhd)
          · exact hflat_eq
        have hs_eq : s₁ = s₂ := Prod.ext hm_eq hbs_eq
        subst hs_eq
        congr 1
        exact ih rest₂ (List.pairwise_cons.1 hpa).2 (List.pairwise_cons.1 hpb).2
          (fun s hs => hva s (List.mem_cons_of_mem _ hs))
          (fun s hs => hvb s (List.mem_cons_of_mem _ hs))
          hda.2 hdb.2 hrest_eq
  exact haux ss₁ ss₂ h₁.2.1 h₂.2.1 h₁.2.2.1 h₂.2.2.1 h₁.2.2.2 h₂.2.2.2 hfl

-- Forward direction: valid Segs flatten to Av1324B!
lemma flattenSegs_av1324 {n : ℕ} {ss : Segs} (h : IsValidSegs n ss) :
    Av1324B (flattenSegs ss) := by
  -- Prove by induction on ss, keeping only blocksValid, pairwise (>), and segsDom!
  have haux : ∀ (a : Segs),
      (a.map Prod.fst).Pairwise (· > ·) →
      (∀ s ∈ a, blocksValid s.1 s.2) →
      segsDom a →
      Av1324B (flattenSegs a) := by
    intro a
    induction a with
    | nil =>
      intro _ _ _ i₁ i₂ i₄ h1 _ _ _ _ _
      simp [flattenSegs] at h1
    | cons s rest ih =>
      intro hpa hva hda
      have hvs := hva s List.mem_cons_self
      intro i₁ i₂ i₄ h1 h2 h4 h12 h24 ⟨hv1, hv2, hv3⟩
      simp only [flattenSegs_cons] at h1 h2 h4 hv1 hv2 hv3
      let fs := flattenSeg s
      have hfs_len : fs.length = (flattenSeg s).length := rfl
      have hlen_app : (flattenSeg s ++ flattenSegs rest).length = fs.length + (flattenSegs rest).length := List.length_append
      have hlen_app2 : (fs ++ flattenSegs rest).length = fs.length + (flattenSegs rest).length := List.length_append
      by_cases hi2 : i₂ < fs.length
      · by_cases hi2_1 : i₂ + 1 < fs.length
        · -- Both i₂ and i₂+1 are inside flattenSeg s = s.1 :: s.2.flatten!
          -- Since i₁ < i₂ and i₂ < fs.length, i₁ < fs.length, so s.1 ≤ fs[i₁] < fs[i₂+1] < fs[i₂]
          have hi1 : i₁ < fs.length := lt_trans h12 hi2
          have hge1 : s.1 ≤ fs[i₁] := flattenSeg_ge s hvs fs[i₁] (List.getElem_mem hi1)
          have h_i2_pos : 0 < i₂ := by omega
          -- So i₂ - 1 and i₂ are indices into s.2.flatten with a descent: s.2.flatten[i₂ - 1] > s.2.flatten[i₂]!
          have hf1 : (fs ++ flattenSegs rest)[i₁] = fs[i₁] := List.getElem_append_left hi1
          have hf2 : (fs ++ flattenSegs rest)[i₂]'(by omega) = fs[i₂] := List.getElem_append_left hi2
          have hf3 : (fs ++ flattenSegs rest)[i₂ + 1] = fs[i₂ + 1] := List.getElem_append_left hi2_1
          rw [hf1] at hv1; rw [hf2] at hv2 hv3; rw [hf3] at hv1 hv2
          -- Find which block j in s.2 contains position i₂ - 1 in s.2.flatten
          have hblock : ∀ (bs : List (List ℕ)) (p : ℕ),
              (∀ b ∈ bs, b ≠ [] ∧ b.Pairwise (· < ·)) →
              (hp : p + 1 < bs.flatten.length) →
              bs.flatten[p + 1] < bs.flatten[p] →
              ∃ j, ∃ (hj : j + 1 < bs.length),
                bs[j].getLast? = some (bs.flatten[p]'(by omega)) ∧
                ∀ q, p < q → (hq : q < bs.flatten.length) →
                  ∃ b₂ ∈ bs.drop (j + 1), bs.flatten[q] ∈ b₂ := by
            intro bs
            induction bs with
            | nil => intro p _ hp _; simp at hp
            | cons b rs ihb =>
              intro p hbs hp hdesc
              simp only [List.flatten_cons] at hp hdesc ⊢
              by_cases hpb : p + 1 < b.length
              · exfalso
                rw [List.getElem_append_left hpb, List.getElem_append_left (by omega)] at hdesc
                have hlt := List.pairwise_iff_getElem.1 (hbs b List.mem_cons_self).2 p (p + 1) (by omega) hpb (by omega)
                omega
              · by_cases hpeq : p + 1 = b.length
                · -- p is the last element of b!
                  have hr_ne : rs ≠ [] := by
                    intro hnil; subst hnil; simp at hp; omega
                  have hr_pos : 0 < rs.length := List.length_pos_iff.2 hr_ne
                  refine ⟨0, by simp; omega, ?_, ?_⟩
                  · simp only [List.getElem_cons_zero]
                    rw [List.getElem_append_left (by omega)]
                    rw [List.getLast?_eq_getElem?]
                    have : b.length - 1 = p := by omega
                    rw [this, List.getElem?_eq_getElem (by omega)]
                  · intro q hq1 hq2
                    rw [List.getElem_append_right (by omega)]
                    have hmem : rs.flatten[q - b.length]'(by rw [List.length_append] at hq2; omega) ∈ rs.flatten :=
                      List.getElem_mem _
                    rw [List.mem_flatten] at hmem
                    simpa using hmem
                · -- p >= b.length, recurse into rs!
                  have hge : b.length ≤ p := by omega
                  have hp' : (p - b.length) + 1 < rs.flatten.length := by rw [List.length_append] at hp; omega
                  have hdesc' : rs.flatten[(p - b.length) + 1] < rs.flatten[p - b.length]'(by omega) := by
                    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hdesc
                    have heq : p + 1 - b.length = (p - b.length) + 1 := by omega
                    simpa [heq] using hdesc
                  obtain ⟨j, hj, hlast, htail_b⟩ := ihb (p - b.length)
                    (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hp' hdesc'
                  refine ⟨j + 1, by simpa using hj, ?_, ?_⟩
                  · simp only [List.getElem_cons_succ]
                    rw [hlast, List.getElem_append_right hge]
                  · intro q hq1 hq2
                    rw [List.getElem_append_right (by omega)]
                    exact htail_b (q - b.length) (by omega) (by rw [List.length_append] at hq2; omega)
          have hp_lt : (i₂ - 1) + 1 < s.2.flatten.length := by
            simp only [fs, flattenSeg, List.length_cons] at hi2_1; omega
          have hfs_i2 : fs[i₂] = s.2.flatten[i₂ - 1]'(by omega) := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₂ ≠ 0)
            rfl
          have hfs_i21 : fs[i₂ + 1] = s.2.flatten[(i₂ - 1) + 1]'hp_lt := by
            simp only [fs, flattenSeg]
            have : (i₂ - 1) + 1 = i₂ := by omega
            simp [this]
          rw [hfs_i2, hfs_i21] at hv2
          obtain ⟨j, hj, hlast, htail_b⟩ := hblock s.2 (i₂ - 1)
            (fun b hb => ⟨(hvs b hb).1, (hvs b hb).2.1⟩) hp_lt hv2
          have hdom := hda.1 j hj (s.2.flatten[i₂ - 1]'(by omega)) hlast
          rw [hfs_i2] at hv3
          by_cases hi4 : i₄ < fs.length
          · rw [List.getElem_append_left hi4] at hv3
            have hfs_i4 : fs[i₄] = s.2.flatten[i₄ - 1]'(by simp only [fs, flattenSeg, List.length_cons] at hi4; omega) := by
              obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₄ ≠ 0)
              rfl
            rw [hfs_i4] at hv3
            obtain ⟨b₂, hb₂, hmem⟩ := htail_b (i₄ - 1) (by omega) (by simp only [fs, flattenSeg, List.length_cons] at hi4; omega)
            have := hdom.1 b₂ hb₂ _ hmem
            omega
          · rw [List.getElem_append_right (by omega)] at hv3
            have hmem : (flattenSegs rest)[i₄ - fs.length]'(by omega) ∈ flattenSegs rest :=
              List.getElem_mem _
            have hlt_r : (flattenSegs rest)[i₄ - (flattenSeg s).length]'(by omega) < s.2.flatten[i₂ - 1]'(by omega) := hdom.2 _ (List.getElem_mem _)
            omega
        · -- i₂ = fs.length - 1, so i₂ + 1 = fs.length is the first element of flattenSegs rest, which is rest[0].1 < s.1!
          -- Meanwhile i₁ < i₂ < fs.length, so s.1 ≤ l[i₁] < l[i₂ + 1] = rest[0].1 < s.1, contradiction!
          have hi1 : i₁ < fs.length := lt_trans h12 hi2
          have hi2_eq : i₂ + 1 = fs.length := by omega
          have hge1 : s.1 ≤ fs[i₁] := flattenSeg_ge s hvs fs[i₁] (List.getElem_mem hi1)
          rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)] at hv1
          have hsub : i₂ + 1 - fs.length = 0 := by omega
          cases rest with
          | nil => simp [flattenSegs] at h2; omega
          | cons r rs =>
            have hr0 : (flattenSegs (r :: rs))[i₂ + 1 - fs.length]'(by omega) = r.1 := by
              simp [hsub, flattenSegs, flattenSeg]
            rw [hr0] at hv1
            have hlt_m : s.1 > r.1 := (List.pairwise_cons.1 hpa).1 r.1 (by simp)
            omega
      · -- fs.length ≤ i₂: both i₂ and i₂+1 and i₄ are in flattenSegs rest!
        -- Wait: what if i₁ < fs.length? Since every element of fs is ≥ s.1 > rest[0].1,
        -- and rest[0].1 is in flattenSegs rest BEFORE i₂ (wait: could i₂ = fs.length?
        -- If i₂ = fs.length, then l[i₂] = rest[0].1 < s.1 ≤ l[i₁], contradicting l[i₁] < l[i₂+1] < l[i₂]!).
        -- If i₂ > fs.length, then rest[0].1 < s.1 ≤ l[i₁] < l[i₂+1] < l[i₂] < l[i₄],
        -- so (0, i₂ - fs.length, i₄ - fs.length) is a 1-32-4 in flattenSegs rest!
        have hlen_rest : i₂ + 1 - fs.length < (flattenSegs rest).length := by omega
        have hi4_rest : i₄ - fs.length < (flattenSegs rest).length := by omega
        have hih := ih (List.pairwise_cons.1 hpa).2 (fun x hx => hva x (List.mem_cons_of_mem _ hx)) hda.2
        by_cases hi1 : i₁ < fs.length
        · have hge1 : s.1 ≤ fs[i₁] := flattenSeg_ge s hvs fs[i₁] (List.getElem_mem hi1)
          rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)] at hv1
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hv2
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hv3
          have heq_idx : i₂ + 1 - fs.length = (i₂ - fs.length) + 1 := by omega
          cases rest with
          | nil => simp [flattenSegs] at h2; omega
          | cons r rs =>
            have hlt_m : s.1 > r.1 := (List.pairwise_cons.1 hpa).1 r.1 (by simp)
            have h0_lt : 0 < i₂ - fs.length := by
              by_contra h0
              have heq0 : i₂ - fs.length = 0 := by omega
              have hr0' : (flattenSegs (r :: rs))[i₂ - fs.length]'(by omega) = r.1 := by
                simp [heq0, flattenSegs, flattenSeg]
              rw [hr0'] at hv2
              omega
            have hr0 : (flattenSegs (r :: rs))[0]'(by simp [flattenSegs, flattenSeg]) = r.1 := by
              simp [flattenSegs, flattenSeg]
            apply hih 0 (i₂ - fs.length) (i₄ - fs.length)
              (by simp [flattenSegs, flattenSeg]) (by omega) hi4_rest h0_lt (by omega)
            refine ⟨?_, ?_, ?_⟩
            · rw [hr0]; have hv1' : fs[i₁] < (flattenSegs (r :: rs))[i₂ - fs.length + 1]'(by omega) := by convert hv1 using 2; omega
              omega
            · convert hv2 using 2; omega
            · exact hv3
        · -- i₁ >= fs.length: all four indices are in flattenSegs rest!
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hv1
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hv2
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hv3
          have heq_idx : i₂ + 1 - fs.length = (i₂ - fs.length) + 1 := by omega
          apply hih (i₁ - fs.length) (i₂ - fs.length) (i₄ - fs.length)
            (by omega) (by omega) hi4_rest (by omega) (by omega)
          exact ⟨by convert hv1 using 2; omega, by convert hv2 using 2; omega, hv3⟩
  exact haux ss h.2.1 h.2.2.1 h.2.2.2

-- Piece B2a: Surjectivity of flattenSegs via greedy splitSegs

def takeInc (a : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([a], [])
  | b :: rest =>
    if a < b then
      let (inc, rem) := takeInc b rest
      (a :: inc, rem)
    else
      ([a], b :: rest)

lemma takeInc_spec (a : ℕ) (l : List ℕ) :
    let (inc, rem) := takeInc a l
    inc ++ rem = a :: l ∧
    inc ≠ [] ∧
    inc.Pairwise (· < ·) ∧
    (∀ x y, inc.getLast? = some x → rem.head? = some y → y ≤ x) ∧
    rem.length ≤ l.length := by
  induction l generalizing a with
  | nil =>
    simp [takeInc]
  | cons b rest ih =>
    simp only [takeInc]
    split_ifs with hab
    · obtain ⟨h1, hne, hpw, hdesc, hlen⟩ := ih b
      set p := takeInc b rest
      have hinc_gt : ∀ z ∈ p.1, a < z := by
        intro z hz
        have hmem : z ∈ b :: rest := by
          rw [← h1]; exact List.mem_append_left _ hz
        have hpw_b : ∀ w ∈ p.1, b ≤ w := by
          cases hp1 : p.1 with
          | nil => exact absurd hp1 hne
          | cons u us =>
            have hhead : u = b := by
              have := congrArg List.head? h1
              rw [hp1] at this; simp at this; exact this
            subst hhead
            rw [hp1, List.pairwise_cons] at hpw
            intro w hw
            rcases List.mem_cons.1 hw with rfl | hwu
            · exact le_rfl
            · exact le_of_lt (hpw.1 w hwu)
        exact lt_of_lt_of_le hab (hpw_b z hz)
      refine ⟨by simpa using h1, by simp, List.pairwise_cons.2 ⟨hinc_gt, hpw⟩, ?_, by simp only [List.length_cons]; omega⟩
      intro x y hx hy
      have hx' : p.1.getLast? = some x := by
        cases hp1 : p.1 with
        | nil => exact absurd hp1 hne
        | cons u us =>
          simp only [List.getLast?_cons_cons] at hx
          simpa [hp1] using hx
      exact hdesc x y hx' hy
    · refine ⟨rfl, by simp, by simp, ?_, le_rfl⟩
      intro x y hx hy
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.some.injEq] at hy
      subst hx; subst hy; omega

def splitInc : List ℕ → List (List ℕ)
  | [] => []
  | a :: rest => (takeInc a rest).1 :: splitInc (takeInc a rest).2
termination_by l => l.length
decreasing_by
  have := (takeInc_spec a rest).2.2.2.2
  simp only [List.length_cons]; omega

lemma splitInc_cons (a : ℕ) (rest : List ℕ) :
    splitInc (a :: rest) = (takeInc a rest).1 :: splitInc (takeInc a rest).2 := by
  rw [splitInc.eq_def]

lemma splitInc_spec (l : List ℕ) :
    (splitInc l).flatten = l ∧
    (∀ b ∈ splitInc l, b ≠ [] ∧ b.Pairwise (· < ·)) ∧
    (∀ j, (hj : j + 1 < (splitInc l).length) →
      ∀ x y, (splitInc l)[j].getLast? = some x → (splitInc l)[j + 1].head? = some y → y ≤ x) := by
  cases l with
  | nil => simp [splitInc]
  | cons a rest =>
    simp only [splitInc_cons]
    obtain ⟨h1, hne, hpw, hdesc, hlen⟩ := takeInc_spec a rest
    set p := takeInc a rest
    have hlt : p.2.length < (a :: rest).length := by simp; omega
    obtain ⟨ih_fl, ih_ok, ih_desc⟩ := splitInc_spec p.2
    refine ⟨by rw [List.flatten_cons]; change p.1 ++ (splitInc p.2).flatten = a :: rest; rw [ih_fl, h1], ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact ⟨hne, hpw⟩
      · exact ih_ok b hb'
    · intro j hj x y hx hy
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hx hy
        have hy' : p.2.head? = some y := by
          cases hsp : splitInc p.2 with
          | nil => rw [hsp] at hj; simp at hj
          | cons b₂ bs₂ =>
            have hsp' : splitInc (takeInc a rest).2 = b₂ :: bs₂ := hsp
            simp only [hsp'] at hy
            rw [hsp] at ih_fl
            simp only [List.getElem_cons_zero] at hy
            have hb2_ne : b₂ ≠ [] := (ih_ok b₂ (by rw [hsp]; exact List.mem_cons_self)).1
            cases b₂ with
            | nil => exact absurd rfl hb2_ne
            | cons z zs =>
              simp only [List.head?_cons, Option.some.injEq] at hy
              subst hy
              rw [← ih_fl]; simp
        exact hdesc x y hx hy'
      | succ j' =>
        simp only [List.getElem_cons_succ] at hx hy
        exact ih_desc j' (by simpa using hj) x y hx hy
termination_by l.length

def splitSegs : List ℕ → Segs
  | [] => []
  | m :: rest =>
    (m, splitInc (rest.takeWhile (fun x => decide (m < x)))) ::
      splitSegs (rest.dropWhile (fun x => decide (m < x)))
termination_by l => l.length
decreasing_by
  have := List.length_dropWhile_le (fun x => decide (m < x)) rest
  simp only [List.length_cons]; omega

lemma splitSegs_basic (l : List ℕ) (hnodup : l.Nodup) :
    flattenSegs (splitSegs l) = l ∧
    ((splitSegs l).map Prod.fst).Pairwise (· > ·) ∧
    (∀ s ∈ splitSegs l, blocksValid s.1 s.2) := by
  cases l with
  | nil => simp [splitSegs, flattenSegs]
  | cons m rest =>
    rw [splitSegs]
    set p : ℕ → Bool := fun x => decide (m < x)
    set seg := rest.takeWhile p
    set rem := rest.dropWhile p
    have hsplit : seg ++ rem = rest := List.takeWhile_append_dropWhile
    have hrem_lt : rem.length < (m :: rest).length := by
      have := List.length_dropWhile_le p rest; simp; omega
    have hnodup_rest : rest.Nodup := (List.nodup_cons.1 hnodup).2
    have hnodup_rem : rem.Nodup := by
      rw [← hsplit] at hnodup_rest
      exact (List.nodup_append.1 hnodup_rest).2.1
    obtain ⟨ih_fl, ih_pw, ih_bv⟩ := splitSegs_basic rem hnodup_rem
    obtain ⟨hsi_fl, hsi_ok, _⟩ := splitInc_spec seg
    have hseg_gt : ∀ x ∈ seg, m < x := fun x hx => of_decide_eq_true (@List.mem_takeWhile_imp _ p rest x hx)
    refine ⟨?_, ?_, ?_⟩
    · rw [flattenSegs_cons, flattenSeg, hsi_fl, ih_fl, List.cons_append, hsplit]
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih_pw⟩
      intro m' hm'
      -- Every segment head in splitSegs rem is ≤ head of rem < m!
      cases hrem : rem with
      | nil => simp [hrem, splitSegs] at hm'
      | cons r rs =>
        have hr_le : r ≤ m := by
          have hfalse : p r = false := by
            have := @List.head?_dropWhile_not _ p rest
            have hrem' : rest.dropWhile p = r :: rs := hrem
            rw [hrem'] at this
            simpa using this
          have := of_decide_eq_false hfalse
          omega
        have hr_ne : r ≠ m := by
          have hr_mem : r ∈ rest := by
            rw [← hsplit, hrem]; simp
          intro heq; subst heq
          exact (List.nodup_cons.1 hnodup).1 hr_mem
        have hr_lt : r < m := lt_of_le_of_ne hr_le hr_ne
        have hrem_heads : ∀ y ∈ (splitSegs (r :: rs)).map Prod.fst, y ≤ r := by
          rw [hrem] at ih_pw
          rw [splitSegs, List.map_cons] at ih_pw ⊢
          rw [List.pairwise_cons] at ih_pw
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy'
          · exact le_rfl
          · exact le_of_lt (ih_pw.1 y hy')
        have := hrem_heads m' (by rwa [← hrem])
        omega
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs'
      · intro b hb
        refine ⟨(hsi_ok b hb).1, (hsi_ok b hb).2, ?_⟩
        intro x hx
        apply hseg_gt x
        rw [← hsi_fl, List.mem_flatten]
        exact ⟨b, hb, hx⟩
      · exact ih_bv s hs'
termination_by l.length

-- Helper: Av1324B is hereditary on suffixes
lemma av1324B_suffix {l₁ l₂ : List ℕ} (h : Av1324B (l₁ ++ l₂)) : Av1324B l₂ := by
  intro i₁ i₂ i₄ h1 h2 h4 h12 h24 hv
  apply h (l₁.length + i₁) (l₁.length + i₂) (l₁.length + i₄)
    (by simp; omega) (by simp; omega) (by simp; omega) (by omega) (by omega)
  have e1 : (l₁ ++ l₂)[l₁.length + i₁]'(by simp; omega) = l₂[i₁] := by
    rw [List.getElem_append_right (by omega)]; simp
  have e2 : (l₁ ++ l₂)[l₁.length + i₂]'(by simp; omega) = l₂[i₂] := by
    rw [List.getElem_append_right (by omega)]; simp
  have e3 : (l₁ ++ l₂)[l₁.length + i₂ + 1]'(by simp; omega) = l₂[i₂ + 1] := by
    rw [List.getElem_append_right (by omega)]
    have : l₁.length + i₂ + 1 - l₁.length = i₂ + 1 := by omega
    simp [this]
  have e4 : (l₁ ++ l₂)[l₁.length + i₄]'(by simp; omega) = l₂[i₄] := by
    rw [List.getElem_append_right (by omega)]; simp
  rw [e1, e2, e3, e4]; exact hv

-- Key lemma: if l is Nodup and Av1324B l, then splitSegs l satisfies segsDom!
lemma splitSegs_segsDom (l : List ℕ) (hnodup : l.Nodup) (hav : Av1324B l) :
    segsDom (splitSegs l) := by
  cases l with
  | nil => simp [splitSegs, segsDom]
  | cons m rest =>
    rw [splitSegs]
    set p : ℕ → Bool := fun x => decide (m < x)
    set seg := rest.takeWhile p
    set rem := rest.dropWhile p
    have hsplit : seg ++ rem = rest := List.takeWhile_append_dropWhile
    have hrem_lt : rem.length < (m :: rest).length := by
      have := List.length_dropWhile_le p rest; simp; omega
    have hnodup_rest : rest.Nodup := (List.nodup_cons.1 hnodup).2
    have hnodup_rem : rem.Nodup := by rw [← hsplit] at hnodup_rest; exact (List.nodup_append.1 hnodup_rest).2.1
    have hav_rem : Av1324B rem := by
      have heq : m :: rest = (m :: seg) ++ rem := by simp [hsplit]
      rw [heq] at hav
      exact av1324B_suffix hav
    have ih := splitSegs_segsDom rem hnodup_rem hav_rem
    obtain ⟨hsi_fl, hsi_ok, hsi_desc⟩ := splitInc_spec seg
    obtain ⟨hrem_fl, _, _⟩ := splitSegs_basic rem hnodup_rem
    have hseg_gt : ∀ x ∈ seg, m < x := fun x hx => of_decide_eq_true (@List.mem_takeWhile_imp _ p rest x hx)
    refine ⟨?_, ih⟩
    intro j hj mx hmx
    -- Locate the index pos in seg where block j ends (so seg[pos] = mx) and block j+1 starts (seg[pos+1] = hd < mx)
    have hloc : ∀ (bs : List (List ℕ)) (j : ℕ), (hj : j + 1 < bs.length) →
        (∀ b ∈ bs, b ≠ []) →
        ∀ mx, bs[j].getLast? = some mx →
        ∃ pos, ∃ (hpos : pos + 1 < bs.flatten.length),
          bs.flatten[pos]'(by omega) = mx ∧
          bs[j + 1].head? = some (bs.flatten[pos + 1]'hpos) ∧
          (∀ b₂ ∈ bs.drop (j + 1), ∀ x ∈ b₂, ∃ q, pos < q ∧ ∃ hq : q < bs.flatten.length, bs.flatten[q]'hq = x) := by
      intro bs
      induction bs with
      | nil => intro j hj; simp at hj
      | cons b rs ihb =>
        intro j hj hne mx hmx
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at hmx
          have hb_ne : b ≠ [] := hne b List.mem_cons_self
          have hb_pos : 0 < b.length := List.length_pos_iff.2 hb_ne
          cases rs with
          | nil => simp at hj
          | cons r₂ rs₂ =>
            have hr2_ne : r₂ ≠ [] := hne r₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            have hr2_pos : 0 < r₂.length := List.length_pos_iff.2 hr2_ne
            have hpos : (b.length - 1) + 1 < (b :: r₂ :: rs₂).flatten.length := by
              simp only [List.flatten_cons, List.length_append]; omega
            refine ⟨b.length - 1, hpos, ?_, ?_, ?_⟩
            · simp only [List.flatten_cons]
              rw [List.getElem_append_left (by omega)]
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hmx
              exact Option.some.inj hmx
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.flatten_cons]
              rw [List.getElem_append_right (by omega)]
              have hsub : b.length - 1 + 1 - b.length = 0 := by omega
              rw [List.getElem_append_left (by omega)]
              cases r₂ with
              | nil => exact absurd rfl hr2_ne
              | cons z zs => simp [hsub]
            · intro b₂ hb₂ x hx
              simp only [List.drop_succ_cons, List.drop_zero] at hb₂
              have hmem : x ∈ (r₂ :: rs₂).flatten := List.mem_flatten.2 ⟨b₂, hb₂, hx⟩
              obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.1 hmem
              have hfl_len : (b :: r₂ :: rs₂).flatten.length = b.length + (r₂ :: rs₂).flatten.length := List.length_append
              refine ⟨b.length + k, by omega, by omega, ?_⟩
              simp only [List.flatten_cons]
              rw [List.getElem_append_right (by omega)]
              simpa using hxk
        | succ j' =>
          simp only [List.getElem_cons_succ] at hmx
          obtain ⟨pos, hpos, h1, h2, h3⟩ := ihb j' (by simpa using hj)
            (fun b' hb' => hne b' (List.mem_cons_of_mem _ hb')) mx hmx
          refine ⟨b.length + pos, by simp only [List.flatten_cons, List.length_append]; omega, ?_, ?_, ?_⟩
          · simp only [List.flatten_cons]
            rw [List.getElem_append_right (by omega)]
            simpa using h1
          · simp only [List.getElem_cons_succ, List.flatten_cons]
            rw [List.getElem_append_right (by omega)]
            have : b.length + pos + 1 - b.length = pos + 1 := by omega
            simpa [this] using h2
          · intro b₂ hb₂ x hx
            simp only [List.drop_succ_cons] at hb₂
            obtain ⟨q, hq1, hq2, hqx⟩ := h3 b₂ hb₂ x hx
            refine ⟨b.length + q, by omega, by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
            simp only [List.flatten_cons]
            rw [List.getElem_append_right (by omega)]
            simpa using hqx
    obtain ⟨pos, hpos, hmx_eq, hhd_eq, htail_loc⟩ :=
      hloc (splitInc seg) j hj (fun b hb => (hsi_ok b hb).1) mx hmx
    have hpos_seg : pos + 1 < seg.length := by rwa [hsi_fl] at hpos
    have hseg_pos : seg[pos]'(by omega) = mx := by
      have := hmx_eq; simp only [hsi_fl] at this; exact this
    have hhd_lt : seg[pos + 1]'hpos_seg < mx := by
      have hle := hsi_desc j hj mx (seg[pos + 1]'hpos_seg) hmx (by simpa [hsi_fl] using hhd_eq)
      have hne : seg[pos + 1]'hpos_seg ≠ seg[pos]'(by omega) := by
        have hnd_seg : seg.Nodup := by rw [← hsplit] at hnodup_rest; exact (List.nodup_append.1 hnodup_rest).1
        intro heq
        have := (List.Nodup.getElem_inj_iff hnd_seg).1 heq
        omega
      rw [hseg_pos] at hne
      omega
    have hm_lt_hd : m < seg[pos + 1]'hpos_seg := hseg_gt _ (List.getElem_mem _)
    have hfull : m :: rest = m :: (seg ++ rem) := by rw [hsplit]
    -- Any element strictly after pos + 1 in seg ++ rem must be < mx (else 1-32-4 at (0, pos+1, pos+2, idx)!)
    have hafter : ∀ idx, pos + 1 < idx → (hidx : idx < (seg ++ rem).length) → (seg ++ rem)[idx]'hidx < mx := by
      intro idx hgt hidx
      have hne : (seg ++ rem)[idx]'hidx ≠ mx := by
        have hnd_sr : (seg ++ rem).Nodup := by rwa [hsplit]
        intro heq
        have heq2 : (seg ++ rem)[idx]'hidx = (seg ++ rem)[pos]'(by rw [List.length_append]; omega) := by
          exact heq.trans (by rw [List.getElem_append_left (by omega), hseg_pos])
        have := (List.Nodup.getElem_inj_iff hnd_sr).1 heq2
        omega
      by_contra hnot
      have hmx_lt : mx < (seg ++ rem)[idx]'hidx := by omega
      have hmr_len : (m :: rest).length = (seg ++ rem).length + 1 := by rw [← hsplit, List.length_cons]
      have hsr_len : (seg ++ rem).length = seg.length + rem.length := List.length_append
      apply hav 0 (pos + 1) (idx + 1) (by simp) (by omega) (by omega) (by omega) (by omega)
      have e0 : (m :: rest)[0]'(by simp) = m := rfl
      have e1 : (m :: rest)[pos + 1]'(by omega) = mx := by
        simp only [← hsplit, List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega)]; exact hseg_pos
      have e2 : (m :: rest)[pos + 1 + 1]'(by omega) = seg[pos + 1]'hpos_seg := by
        simp only [← hsplit, List.getElem_cons_succ]
        rw [List.getElem_append_left hpos_seg]
      have e3 : (m :: rest)[idx + 1]'(by omega) = (seg ++ rem)[idx]'hidx := by
        simp only [← hsplit, List.getElem_cons_succ]
      rw [e0, e1, e2, e3]
      exact ⟨hm_lt_hd, hhd_lt, hmx_lt⟩
    constructor
    · intro b₂ hb₂ x hx
      obtain ⟨q, hq1, hq2, hqx⟩ := htail_loc b₂ hb₂ x hx
      have hq_seg : q < seg.length := by rwa [hsi_fl] at hq2
      have hqx' : seg[q]'hq_seg = x := by simpa [hsi_fl] using hqx
      by_cases hq_eq : q = pos + 1
      · subst hq_eq; rw [← hqx']; exact hhd_lt
      · have hgt : pos + 1 < q := by omega
        have := hafter q hgt (by rw [List.length_append]; omega)
        rw [List.getElem_append_left hq_seg, hqx'] at this
        exact this
    · intro x hx
      rw [hrem_fl] at hx
      obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.1 hx
      have := hafter (seg.length + k) (by omega) (by rw [List.length_append]; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [hxk] using this
termination_by l.length

lemma flattenSegs_surj {n : ℕ} {l : List ℕ} (hperm : l.Perm (List.range n)) (hav : Av1324B l) :
    ∃ ss, IsValidSegs n ss ∧ flattenSegs ss = l := by
  have hnd : l.Nodup := hperm.nodup_iff.2 List.nodup_range
  obtain ⟨hfl, hpw, hbv⟩ := splitSegs_basic l hnd
  have hdom := splitSegs_segsDom l hnd hav
  exact ⟨splitSegs l, ⟨by rwa [hfl], hpw, hbv, hdom⟩, hfl⟩

-- Piece B2b: Cervetti's ECO counting of IsValidSegs n -> pCatB n k

def shiftSeg (s : Seg) : Seg := (s.1 + 1, s.2.map (List.map (· + 1)))
def unshiftSeg (s : Seg) : Seg := (s.1 - 1, s.2.map (List.map (· - 1)))
def shiftSegs (ss : Segs) : Segs := ss.map shiftSeg
def unshiftSegs (ss : Segs) : Segs := ss.map unshiftSeg

lemma unshiftSeg_shiftSeg (s : Seg) : unshiftSeg (shiftSeg s) = s := by
  cases s with | mk m bs =>
  simp only [unshiftSeg, shiftSeg, Nat.add_sub_cancel, List.map_map, Function.comp_def,
    Prod.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id bs]
  apply List.map_congr_left
  intro b _
  simp [List.map_map, Function.comp_def]

lemma unshiftSegs_shiftSegs (ss : Segs) : unshiftSegs (shiftSegs ss) = ss := by
  simp [unshiftSegs, shiftSegs, List.map_map, Function.comp_def, unshiftSeg_shiftSeg]

lemma shiftSeg_unshiftSeg (s : Seg) (h : ∀ x ∈ flattenSeg s, 1 ≤ x) :
    shiftSeg (unshiftSeg s) = s := by
  cases s with | mk m bs =>
  simp only [shiftSeg, unshiftSeg, Prod.mk.injEq, List.map_map, Function.comp_def]
  constructor
  · have hm := h m (by simp [flattenSeg]); omega
  · conv_rhs => rw [← List.map_id bs]
    apply List.map_congr_left
    intro b hb
    conv_rhs => rw [← List.map_id b]
    apply List.map_congr_left
    intro x hx
    have hx1 := h x (by simp [flattenSeg, List.mem_flatten]; exact Or.inr ⟨b, hb, hx⟩)
    simp; omega

lemma shiftSegs_unshiftSegs (ss : Segs) (h : ∀ x ∈ flattenSegs ss, 1 ≤ x) :
    shiftSegs (unshiftSegs ss) = ss := by
  simp only [shiftSegs, unshiftSegs, List.map_map, Function.comp_def]
  conv_rhs => rw [← List.map_id ss]
  apply List.map_congr_left
  intro s hs
  exact shiftSeg_unshiftSeg s (fun x hx => h x (List.mem_flatMap.2 ⟨s, hs, hx⟩))

lemma flattenSeg_shiftSeg (s : Seg) : flattenSeg (shiftSeg s) = (flattenSeg s).map (· + 1) := by
  cases s with | mk m bs =>
  simp [flattenSeg, shiftSeg, List.map_flatten, List.map_map, Function.comp_def]

lemma flattenSegs_shiftSegs (ss : Segs) : flattenSegs (shiftSegs ss) = (flattenSegs ss).map (· + 1) := by
  simp only [flattenSegs, shiftSegs, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro s _; exact flattenSeg_shiftSeg s

lemma flattenSeg_unshiftSeg (s : Seg) : flattenSeg (unshiftSeg s) = (flattenSeg s).map (· - 1) := by
  cases s with | mk m bs =>
  simp [flattenSeg, unshiftSeg, List.map_flatten, List.map_map, Function.comp_def]

lemma flattenSegs_unshiftSegs (ss : Segs) : flattenSegs (unshiftSegs ss) = (flattenSegs ss).map (· - 1) := by
  simp only [flattenSegs, unshiftSegs, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro s _; exact flattenSeg_unshiftSeg s

lemma range_succ_eq_cons_mapB (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    simp

-- Helper: decompose a valid Segs of size n+1 as segPref ++ [(0, B)]
lemma validSegs_last_zero {n : ℕ} {ss : Segs} (h : IsValidSegs (n + 1) ss) :
    ∃ segPref B, ss = segPref ++ [(0, B)] := by
  have hne : ss ≠ [] := by
    intro hnil; subst hnil
    have := h.1.length_eq; simp [flattenSegs] at this
  have hlast_eq := List.dropLast_append_getLast hne
  set last := ss.getLast hne
  have h0mem : 0 ∈ flattenSegs ss := by rw [h.1.mem_iff]; simp
  rw [← hlast_eq] at h0mem
  simp only [flattenSegs, List.flatMap_append, List.flatMap_singleton, List.mem_append] at h0mem
  have hlast_fst : last.1 = 0 := by
    rcases h0mem with h_in | h_last
    · exfalso
      rw [List.mem_flatMap] at h_in
      obtain ⟨s, hs, h0s⟩ := h_in
      have hge := flattenSeg_ge s (h.2.2.1 s (by rw [← hlast_eq]; exact List.mem_append_left _ hs)) 0 h0s
      have hpw := h.2.1
      rw [← hlast_eq, List.map_append, List.map_singleton, List.pairwise_append] at hpw
      have hgt : s.1 > last.1 := hpw.2.2 s.1 (List.mem_map.2 ⟨s, hs, rfl⟩) last.1 (by simp)
      omega
    · have hge := flattenSeg_ge last (h.2.2.1 last (List.getLast_mem hne)) 0 h_last
      omega
  refine ⟨ss.dropLast, last.2, ?_⟩
  have : last = (0, last.2) := Prod.ext hlast_fst rfl
  rw [← this]; exact hlast_eq.symm

-- Label of a Segs: last segment's block count + 1 (for n >= 1), or 0 for n = 0
def segsLabel (ss : Segs) : ℕ :=
  match ss.getLast? with
  | none => 0
  | some s => s.2.length + 1

def SegsSet (n k : ℕ) : Set Segs := {ss | IsValidSegs n ss ∧ segsLabel ss = k}

lemma SegsSet_zero_zero : SegsSet 0 0 = {[]} := by
  ext ss
  simp only [SegsSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, _⟩
    cases ss with
    | nil => rfl
    | cons s rest =>
      have := h.1.length_eq
      simp [flattenSegs, flattenSeg] at this
  · rintro rfl
    exact ⟨⟨by simp [flattenSegs], by simp, fun _ hc => by simp at hc, trivial⟩, rfl⟩

lemma SegsSet_zero_succ (k : ℕ) : SegsSet 0 (k + 1) = ∅ := by
  ext ss
  simp only [SegsSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h hl
  cases ss with
  | nil => simp [segsLabel] at hl
  | cons s rest =>
    have := h.1.length_eq; simp [flattenSegs, flattenSeg] at this

lemma SegsSet_succ_zero (n : ℕ) : SegsSet (n + 1) 0 = ∅ := by
  ext ss
  simp only [SegsSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h hl
  obtain ⟨segPref, B, rfl⟩ := validSegs_last_zero h
  simp [segsLabel] at hl

lemma SegsSet_label_le {n : ℕ} {ss : Segs} (h : IsValidSegs n ss) : segsLabel ss ≤ n := by
  cases n with
  | zero =>
    have hnil : ss = [] := by
      cases ss with
      | nil => rfl
      | cons s rest => have := h.1.length_eq; simp [flattenSegs, flattenSeg] at this
    subst hnil; simp [segsLabel]
  | succ n =>
    obtain ⟨segPref, B, rfl⟩ := validSegs_last_zero h
    simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    have hlen : (flattenSegs (segPref ++ [(0, B)])).length = n + 1 := by simpa using h.1.length_eq
    have hbv := h.2.2.1 (0, B) (by simp)
    have hB_le : B.length ≤ B.flatten.length := by
      have haux : ∀ (bs : List (List ℕ)), (∀ b ∈ bs, b ≠ []) → bs.length ≤ bs.flatten.length := by
        intro bs; induction bs with
        | nil => intro _; simp
        | cons b rest ih =>
          intro hne
          simp only [List.flatten_cons, List.length_append, List.length_cons]
          have hpos : 1 ≤ b.length := List.length_pos_iff.2 (hne b List.mem_cons_self)
          have := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
          omega
      exact haux B (fun b hb => (hbv b hb).1)
    simp only [flattenSegs, List.flatMap_append, List.flatMap_singleton, flattenSeg,
      List.length_append, List.length_cons] at hlen
    omega

-- The 4 Cervetti expansion maps on Segs
def expIV (ss : Segs) : Segs :=
  match ss.reverse with
  | [] => [(0, [])]
  | (_, B) :: prefRev =>
    shiftSegs prefRev.reverse ++ [(0, B.map (List.map (· + 1)) ++ [[1]])]

def expI (ss : Segs) : Segs :=
  match ss.reverse with
  | [] => [(0, [])]
  | (_, B) :: prefRev =>
    shiftSegs prefRev.reverse ++ [(1, []), (0, B.map (List.map (· + 1)))]

def expIII (p : ℕ) (ss : Segs) : Segs :=
  match ss.reverse with
  | [] => [(0, [])]
  | (_, B) :: prefRev =>
    let B' := B.map (List.map (· + 1))
    let b := B'.getD p []
    shiftSegs prefRev.reverse ++ [(0, B'.take p ++ [1 :: b] ++ B'.drop (p + 1))]

def expII (k j : ℕ) (ss : Segs) : Segs :=
  match ss.reverse with
  | [] => [(0, [])]
  | (_, B) :: prefRev =>
    let B' := B.map (List.map (· + 1))
    let sIdx := B'.length - k - 1
    let kept := B'.take sIdx ++ [B'.getD (sIdx + j) []]
    let moved := (B'.drop sIdx).take j ++ B'.drop (sIdx + j + 1)
    shiftSegs prefRev.reverse ++ [(1, kept), (0, moved)]

-- Helper lemmas for segsDom on append
lemma segsDom_append_iff (a b : Segs) :
    segsDom (a ++ b) ↔
      segsDom a ∧ segsDom b ∧
      ∀ s ∈ a, ∀ j, (hj : j + 1 < s.2.length) →
        ∀ mx, s.2[j].getLast? = some mx → ∀ x ∈ flattenSegs b, x < mx := by
  induction a with
  | nil => simp [segsDom]
  | cons s rest ih =>
    simp only [List.cons_append, segsDom, flattenSegs, List.flatMap_append, List.mem_append]
    rw [ih]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨fun j hj mx hmx => ⟨(h1 j hj mx hmx).1, fun x hx => (h1 j hj mx hmx).2 x (Or.inl hx)⟩, h2⟩,
        h3, ?_⟩
      intro s' hs' j hj mx hmx x hx
      rcases List.mem_cons.1 hs' with rfl | hs''
      · exact (h1 j hj mx hmx).2 x (Or.inr hx)
      · exact h4 s' hs'' j hj mx hmx x hx
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun j hj mx hmx => ⟨(h1 j hj mx hmx).1, fun x hx => ?_⟩, h2, h3,
        fun s' hs' => h4 s' (List.mem_cons_of_mem _ hs')⟩
      rcases hx with hx1 | hx2
      · exact (h1 j hj mx hmx).2 x hx1
      · exact h4 s List.mem_cons_self j hj mx hmx x hx2

lemma segsDom_singleton (m : ℕ) (B : List (List ℕ)) :
    segsDom [(m, B)] ↔
      ∀ j, (hj : j + 1 < B.length) → ∀ mx, B[j].getLast? = some mx →
        ∀ b₂ ∈ B.drop (j + 1), ∀ x ∈ b₂, x < mx := by
  simp [segsDom, flattenSegs]

lemma segsDom_shiftSegs {ss : Segs} (h : segsDom ss) : segsDom (shiftSegs ss) := by
  induction ss with
  | nil => trivial
  | cons s rest ih =>
    simp only [shiftSegs, List.map_cons, segsDom]
    refine ⟨?_, ih h.2⟩
    intro j hj mx hmx
    simp only [shiftSeg, List.length_map] at hj
    simp only [shiftSeg, List.getElem_map] at hmx
    cases hlast : s.2[j].getLast? with
    | none => simp [List.getLast?_map, hlast] at hmx
    | some mx0 =>
      rw [List.getLast?_map, hlast] at hmx
      simp only [Option.map_some, Option.some.injEq] at hmx
      have hdom := h.1 j hj mx0 hlast
      constructor
      · intro b₂ hb₂ x hx
        simp only [shiftSeg, ← List.map_drop, List.mem_map] at hb₂
        obtain ⟨b₀, hb₀, rfl⟩ := hb₂
        rw [List.mem_map] at hx
        obtain ⟨x₀, hx₀, rfl⟩ := hx
        have := hdom.1 b₀ hb₀ x₀ hx₀
        omega
      · intro x hx
        change x ∈ flattenSegs (shiftSegs rest) at hx
        rw [flattenSegs_shiftSegs, List.mem_map] at hx
        obtain ⟨x₀, hx₀, rfl⟩ := hx
        have := hdom.2 x₀ hx₀
        omega

-- Helper: in a valid Segs = segPref ++ [(0, B)], all elements of flattenSegs segPref are >= 1,
-- and all elements of B.flatten are >= 1
lemma validSegs_init_pos {n : ℕ} {prefInit : Segs} {B : List (List ℕ)}
    (h : IsValidSegs (n + 1) (prefInit ++ [(0, B)])) :
    (∀ s ∈ prefInit, 1 ≤ s.1) ∧
    (∀ x ∈ flattenSegs prefInit, 1 ≤ x) ∧
    (∀ b ∈ B, ∀ x ∈ b, 1 ≤ x) := by
  have h1 : ∀ s ∈ prefInit, 1 ≤ s.1 := by
    intro s hs
    have hpw := h.2.1
    rw [List.map_append, List.map_singleton, List.pairwise_append] at hpw
    have hgt : s.1 > 0 := hpw.2.2 s.1 (List.mem_map.2 ⟨s, hs, rfl⟩) 0 (by simp)
    omega
  refine ⟨h1, ?_, ?_⟩
  · intro x hx
    rw [flattenSegs, List.mem_flatMap] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    have hge := flattenSeg_ge s (h.2.2.1 s (List.mem_append_left _ hs)) x hxs
    have := h1 s hs
    omega
  · intro b hb x hx
    have hgt := (h.2.2.1 (0, B) (by simp) b hb).2.2 x hx
    omega

-- Helper: perm of flattenSegs under shift + insert 0
lemma perm_insert_zero_shift {n : ℕ} {l l' : List ℕ}
    (hl : l.Perm (List.range n)) (hrel : l'.Perm (0 :: l.map (· + 1))) :
    l'.Perm (List.range (n + 1)) := by
  rw [range_succ_eq_cons_mapB n]
  exact hrel.trans (List.Perm.cons 0 (hl.map (· + 1)))

-- Helper: flattenSegs (pref ++ tail) = flattenSegs pref ++ flattenSegs tail
lemma flattenSegs_append (a b : Segs) : flattenSegs (a ++ b) = flattenSegs a ++ flattenSegs b :=
  List.flatMap_append

-- Helper: perm of blocks.flatten when permuting blocks
lemma perm_flatten_of_perm {α : Type*} {l₁ l₂ : List (List α)} (h : l₁.Perm l₂) :
    l₁.flatten.Perm l₂.flatten := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a _ ih => simpa using ih.append_left a
  | swap a b l =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact (List.perm_append_comm.append_right l.flatten)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

-- Now prove each of expIV, expI, expIII, expII maps valid Segs to valid Segs with exact label!
lemma expIV_mem {n k : ℕ} {ss : Segs} (h : ss ∈ SegsSet n k) :
    expIV ss ∈ SegsSet (n + 1) (k + 1) := by
  cases n with
  | zero =>
    cases k with
    | zero =>
      rw [SegsSet_zero_zero, Set.mem_singleton_iff] at h
      subst h
      refine ⟨⟨by simp [expIV, flattenSegs, flattenSeg], by simp [expIV], ?_, by simp [expIV, segsDom]⟩,
        by simp [expIV, segsLabel]⟩
      intro s hs; simp [expIV] at hs; subst hs; intro b hb; cases hb
    | succ k => rw [SegsSet_zero_succ] at h; cases h
  | succ n =>
    obtain ⟨segPref, B, rfl⟩ := validSegs_last_zero h.1
    have hlab : B.length + 1 = k := by simpa [segsLabel] using h.2
    have hrev : (segPref ++ [(0, B)]).reverse = (0, B) :: segPref.reverse := by simp
    simp only [expIV, hrev, List.reverse_reverse]
    set B' := B.map (List.map (· + 1))
    obtain ⟨hinit_pos, _, hB_pos⟩ := validSegs_init_pos h.1
    have hdom_all := (segsDom_append_iff segPref [(0, B)]).1 h.1.2.2.2
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp [segsLabel, B', hlab]⟩
    · apply perm_insert_zero_shift h.1.1
      rw [flattenSegs_append, flattenSegs_shiftSegs]
      simp only [flattenSegs, List.flatMap_append, List.flatMap_singleton, flattenSeg,
        List.flatten_append, List.flatten_singleton, List.map_append, List.map_cons, zero_add]
      have hB'fl : B'.flatten = B.flatten.map (· + 1) := by
        simp [B', List.map_flatten, List.map_map, Function.comp_def]
      rw [hB'fl]
      -- (init_shifted ++ 0 :: (B_shifted ++ [1])) ~ 0 :: (init_shifted ++ 1 :: B_shifted)
      change ((flattenSegs segPref).map (· + 1) ++ 0 :: (B.flatten.map (· + 1) ++ [1])).Perm
        (0 :: ((flattenSegs segPref).map (· + 1) ++ 1 :: B.flatten.map (· + 1)))
      have h1 : (flattenSegs segPref).map (· + 1) ++ 0 :: (B.flatten.map (· + 1) ++ [1])
          = ((flattenSegs segPref).map (· + 1) ++ 0 :: B.flatten.map (· + 1)) ++ [1] := by simp [List.append_assoc]
      rw [h1]
      have h2 : (((flattenSegs segPref).map (· + 1) ++ 0 :: B.flatten.map (· + 1)) ++ [1]).Perm
          (0 :: ((flattenSegs segPref).map (· + 1) ++ (B.flatten.map (· + 1) ++ [1]))) := by
        rw [List.append_assoc]; exact List.perm_middle
      have h3 : (B.flatten.map (· + 1) ++ [1]).Perm (1 :: B.flatten.map (· + 1)) :=
        List.perm_append_comm
      exact h2.trans (List.Perm.cons 0 (List.Perm.append_left _ h3))
    · rw [List.map_append, List.map_singleton, List.pairwise_append]
      have hpw_init := (List.pairwise_append.1 (by simpa [List.map_append] using h.1.2.1)).1
      refine ⟨?_, by simp, ?_⟩
      · have heq : (shiftSegs segPref).map Prod.fst = (segPref.map Prod.fst).map (· + 1) := by
          simp [shiftSegs, shiftSeg, List.map_map, Function.comp_def]
        rw [heq]
        exact hpw_init.map (· + 1) (fun _ _ hab => by omega)
      · intro a ha b hb
        simp only [List.mem_singleton] at hb; subst hb
        simp only [shiftSegs, List.mem_map] at ha
        obtain ⟨s, ⟨s₀, hs₀, rfl⟩, rfl⟩ := ha
        simp [shiftSeg]
    · intro s hs
      rw [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · simp only [shiftSegs, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        intro b hb
        simp only [shiftSeg, List.mem_map] at hb
        obtain ⟨b₀, hb₀, rfl⟩ := hb
        have hbv := h.1.2.2.1 s₀ (List.mem_append_left _ hs₀) b₀ hb₀
        refine ⟨by simp [hbv.1], hbv.2.1.map (· + 1) (fun _ _ hlt => by omega), ?_⟩
        intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
        have := hbv.2.2 x₀ hx₀; simp [shiftSeg]; omega
      · intro b hb
        rw [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · simp only [B', List.mem_map] at hb
          obtain ⟨b₀, hb₀, rfl⟩ := hb
          have hbv := h.1.2.2.1 (0, B) (by simp) b₀ hb₀
          refine ⟨by simp [hbv.1], hbv.2.1.map (· + 1) (fun _ _ hlt => by omega), ?_⟩
          intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx; omega
        · exact ⟨by simp, by simp, fun x hx => by simp at hx; omega⟩
    · rw [segsDom_append_iff]
      refine ⟨segsDom_shiftSegs hdom_all.1, ?_, ?_⟩
      · rw [segsDom_singleton]
        intro j hj mx hmx b₂ hb₂ x hx
        simp only [List.length_append, List.length_singleton, B', List.length_map] at hj
        have hj' : j < B.length := by omega
        rw [List.getElem_append_left (by simp [B', hj'])] at hmx
        simp only [B', List.getElem_map] at hmx
        cases hlast : B[j].getLast? with
        | none => simp [List.getLast?_map, hlast] at hmx
        | some mx0 =>
          rw [List.getLast?_map, hlast] at hmx
          simp only [Option.map_some, Option.some.injEq] at hmx
          have hmx0_pos : 1 ≤ mx0 := hB_pos B[j] (List.getElem_mem hj') mx0 (List.mem_of_getLast? hlast)
          rw [List.drop_append_of_le_length (by simp [B']; omega), List.mem_append, List.mem_singleton] at hb₂
          rcases hb₂ with hb₂ | rfl
          · rw [← List.map_drop, List.mem_map] at hb₂
            obtain ⟨b₀, hb₀, rfl⟩ := hb₂
            rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
            have hlt_j : j + 1 < B.length := by
              by_contra hge
              have : B.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
              rw [this] at hb₀; cases hb₀
            have := (segsDom_singleton 0 B).1 hdom_all.2.1 j hlt_j mx0 hlast b₀ hb₀ x₀ hx₀
            omega
          · simp at hx; omega
      · intro s hs j hj mx hmx x hx
        simp only [shiftSegs, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        simp only [shiftSeg, List.length_map] at hj
        simp only [shiftSeg, List.getElem_map] at hmx
        cases hlast : s₀.2[j].getLast? with
        | none => simp [List.getLast?_map, hlast] at hmx
        | some mx0 =>
          rw [List.getLast?_map, hlast] at hmx
          simp only [Option.map_some, Option.some.injEq] at hmx
          have hmx0_pos : 1 ≤ mx0 := by
            have := (h.1.2.2.1 s₀ (List.mem_append_left _ hs₀) s₀.2[j] (List.getElem_mem _)).2.2 mx0 (List.mem_of_getLast? hlast)
            have := hinit_pos s₀ hs₀; omega
          simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.mem_cons,
            List.flatten_append, List.flatten_singleton, List.mem_append, List.mem_singleton] at hx
          rcases hx with rfl | (hx | hx1)
          · omega
          · rw [List.mem_flatten] at hx
            obtain ⟨b', hb', hxb'⟩ := hx
            simp only [B', List.mem_map] at hb'
            obtain ⟨b₀, hb₀, rfl⟩ := hb'
            rw [List.mem_map] at hxb'; obtain ⟨x₀, hx₀, rfl⟩ := hxb'
            have hmem0 : x₀ ∈ flattenSegs [(0, B)] := by
              simp [flattenSegs, flattenSeg, List.mem_flatten]; exact Or.inr ⟨b₀, hb₀, hx₀⟩
            have := hdom_all.2.2 s₀ hs₀ j hj mx0 hlast x₀ hmem0
            omega
          · simp at hx1; omega


lemma expIII_append (p : ℕ) (prefInit : Segs) (B : List (List ℕ)) :
    expIII p (prefInit ++ [(0, B)]) =
      let B' := B.map (List.map (· + 1))
      shiftSegs prefInit ++ [(0, B'.take p ++ [1 :: B'.getD p []] ++ B'.drop (p + 1))] := by
  simp only [expIII, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]

lemma expII_append (k j : ℕ) (prefInit : Segs) (B : List (List ℕ)) :
    expII k j (prefInit ++ [(0, B)]) =
      let B' := B.map (List.map (· + 1))
      let sIdx := B'.length - k - 1
      shiftSegs prefInit ++ [(1, B'.take sIdx ++ [B'.getD (sIdx + j) []]),
        (0, (B'.drop sIdx).take j ++ B'.drop (sIdx + j + 1))] := by
  simp only [expII, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]


lemma expI_mem {n k : ℕ} {ss : Segs} (h : ss ∈ SegsSet n (k + 1)) :
    expI ss ∈ SegsSet (n + 1) (k + 1) := by
  cases n with
  | zero =>
    rw [SegsSet_zero_succ] at h; exact False.elim h
  | succ n =>
    obtain ⟨segPref, B, rfl⟩ := validSegs_last_zero h.1
    have hBlen : B.length = k := by
      have hl := h.2
      simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hl
      omega
    have hexp : expI (segPref ++ [(0, B)]) = shiftSegs segPref ++ [(1, []), (0, B.map (List.map (· + 1)))] := by
      simp [expI, List.reverse_append]
    rw [hexp]
    set B' := B.map (List.map (· + 1))
    obtain ⟨hinit_pos, hinit_fl_pos, hB_pos⟩ := validSegs_init_pos h.1
    have hdom_all := (segsDom_append_iff segPref [(0, B)]).1 h.1.2.2.2
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · apply perm_insert_zero_shift h.1.1
      rw [flattenSegs_append, flattenSegs_append, flattenSegs_shiftSegs]
      simp only [flattenSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        flattenSeg, List.flatten_nil, List.map_append, List.map_cons]
      have hB'_fl : B'.flatten = B.flatten.map (· + 1) := by simp [B', List.map_flatten]
      rw [hB'_fl]
      have hswap : (1 :: 0 :: B.flatten.map (· + 1)).Perm (0 :: 1 :: B.flatten.map (· + 1)) :=
        List.Perm.swap 0 1 _
      exact (hswap.append_left _).trans List.perm_middle
    · rw [List.map_append, List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · have hpw := h.1.2.1
        rw [List.map_append, List.pairwise_append] at hpw
        simp only [shiftSegs, List.map_map, Function.comp_def, shiftSeg]
        rw [show (fun x : Seg => x.1 + 1) = (· + 1) ∘ Prod.fst from rfl, ← List.map_map]
        exact List.pairwise_map.2 (hpw.1.imp (fun hgt => by omega))
      · intro a ha b hb
        simp only [shiftSegs, List.map_map, Function.comp_def, shiftSeg, List.mem_map] at ha
        obtain ⟨s, hs, rfl⟩ := ha
        have hs1 := hinit_pos s hs
        simp at hb; rcases hb with rfl | rfl <;> omega
    · intro s hs
      rw [List.mem_append] at hs
      rcases hs with hs | hs
      · simp only [shiftSegs, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        intro b hb
        simp only [shiftSeg, List.mem_map] at hb
        obtain ⟨b₀, hb₀, rfl⟩ := hb
        have hbv := h.1.2.2.1 s₀ (List.mem_append_left _ hs₀) b₀ hb₀
        refine ⟨by simp [hbv.1], List.pairwise_map.2 (hbv.2.1.imp (fun hlt => by omega)), ?_⟩
        intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
        have := hbv.2.2 x₀ hx₀; simp [shiftSeg]; omega
      · simp at hs
        rcases hs with rfl | rfl
        · intro b hb; cases hb
        · intro b hb
          simp only [B', List.mem_map] at hb
          obtain ⟨b₀, hb₀, rfl⟩ := hb
          have hbv := h.1.2.2.1 (0, B) (by simp) b₀ hb₀
          refine ⟨by simp [hbv.1], List.pairwise_map.2 (hbv.2.1.imp (fun hlt => by omega)), ?_⟩
          intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx; omega
    · rw [segsDom_append_iff]
      refine ⟨segsDom_shiftSegs hdom_all.1, ?_, ?_⟩
      · refine ⟨fun j hj => by simp at hj, ?_⟩
        have hsd := segsDom_shiftSegs hdom_all.2.1
        rw [segsDom_singleton]
        exact (segsDom_singleton 1 B').1 (by simpa [shiftSegs, shiftSeg, B'] using hsd)
      · intro s hs j hj mx hmx x hx
        simp only [shiftSegs, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        simp only [shiftSeg, List.length_map] at hj
        simp only [shiftSeg, List.getElem_map] at hmx
        cases hlast : s₀.2[j].getLast? with
        | none => simp [List.getLast?_map, hlast] at hmx
        | some mx0 =>
          rw [List.getLast?_map, hlast] at hmx
          simp only [Option.map_some, Option.some.injEq] at hmx
          have hmx0_pos : 1 ≤ mx0 := by
            have := (h.1.2.2.1 s₀ (List.mem_append_left _ hs₀) s₀.2[j] (List.getElem_mem _)).2.2 mx0 (List.mem_of_getLast? hlast)
            have := hinit_pos s₀ hs₀; omega
          simp only [flattenSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            flattenSeg, List.flatten_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | rfl | hx
          · omega
          · omega
          · rw [List.mem_flatten] at hx
            obtain ⟨b', hb', hxb'⟩ := hx
            simp only [B', List.mem_map] at hb'
            obtain ⟨b₀, hb₀, rfl⟩ := hb'
            rw [List.mem_map] at hxb'; obtain ⟨x₀, hx₀, rfl⟩ := hxb'
            have hmem0 : x₀ ∈ flattenSegs [(0, B)] := by
              simp [flattenSegs, flattenSeg, List.mem_flatten]; exact Or.inr ⟨b₀, hb₀, hx₀⟩
            have := hdom_all.2.2 s₀ hs₀ j hj mx0 hlast x₀ hmem0
            omega
    · simp [segsLabel, B', hBlen]

lemma expIII_mem {n k p : ℕ} {ss : Segs} (hp : p < k) (h : ss ∈ SegsSet n (k + 1)) :
    expIII p ss ∈ SegsSet (n + 1) (k + 1) := by
  cases n with
  | zero =>
    rw [SegsSet_zero_succ] at h; exact False.elim h
  | succ n =>
    obtain ⟨segPref, B, rfl⟩ := validSegs_last_zero h.1
    have hBlen : B.length = k := by
      have hl := h.2
      simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hl
      omega
    set B' := B.map (List.map (· + 1))
    have hB'len : B'.length = k := by simp [B', hBlen]
    have hp' : p < B'.length := by omega
    have hgetD : B'.getD p [] = B'[p]'hp' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp', Option.getD_some]
    set Bnew := B'.take p ++ [1 :: B'[p]'hp'] ++ B'.drop (p + 1)
    have hexp : expIII p (segPref ++ [(0, B)]) = shiftSegs segPref ++ [(0, Bnew)] := by
      rw [expIII_append]; dsimp only; rw [hgetD]
    rw [hexp]
    have hBnew_len : Bnew.length = k := by
      simp only [Bnew, List.length_append, List.length_take, List.length_singleton, List.length_drop]
      omega
    have hB'_split : B' = B'.take p ++ [B'[p]'hp'] ++ B'.drop (p + 1) := by
      calc B' = B'.take p ++ B'.drop p := (List.take_append_drop p B').symm
        _ = B'.take p ++ (B'[p]'hp' :: B'.drop (p + 1)) := by rw [List.drop_eq_getElem_cons hp']
        _ = B'.take p ++ [B'[p]'hp'] ++ B'.drop (p + 1) := by simp [List.append_assoc]
    obtain ⟨hinit_pos, hinit_fl_pos, hB_pos⟩ := validSegs_init_pos h.1
    have hdom_all := (segsDom_append_iff segPref [(0, B)]).1 h.1.2.2.2
    have hbp_ne : B'[p]'hp' ≠ [] := by
      have hpB : p < B.length := by omega
      have := (h.1.2.2.1 (0, B) (by simp) (B[p]'hpB) (List.getElem_mem hpB)).1
      simp [B', this]
    have hget_Bnew : ∀ i (hi : i < k),
        Bnew[i]'(by omega) = if i = p then 1 :: B'[p]'hp' else B'[i]'(by omega) := by
      intro i hi
      by_cases hlt : i < p
      · have hne : i ≠ p := by omega
        simp only [hne, ↓reduceIte, Bnew, List.append_assoc]
        rw [List.getElem_append_left (by simp <;> omega), List.getElem_take]
      · by_cases heq : i = p
        · subst heq
          simp only [↓reduceIte, Bnew]
          rw [List.getElem_append_left (by simp <;> omega),
              List.getElem_append_right (by simp <;> omega)]
          have hlen_tk : (B'.take i).length = i := by simp [hB'len]; omega
          simp only [hlen_tk, Nat.sub_self, List.getElem_singleton]
        · simp only [heq, ↓reduceIte, Bnew]
          rw [List.getElem_append_right (by simp <;> omega)]
          simp only [List.length_append, List.length_take, List.length_singleton, List.getElem_drop]
          have hidx : p + 1 + (i - (min p B'.length + 1)) = i := by omega
          simp only [hidx]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · apply perm_insert_zero_shift h.1.1
      rw [flattenSegs_append, flattenSegs_append, flattenSegs_shiftSegs]
      simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.map_append, List.map_cons]
      have hB'_fl : B'.flatten = B.flatten.map (· + 1) := by simp [B', List.map_flatten]
      have hBnew_fl : Bnew.flatten.Perm (1 :: B'.flatten) := by
        conv_rhs => rw [hB'_split]
        simp only [Bnew, List.flatten_append, List.flatten_singleton, List.append_assoc, List.cons_append]
        exact List.perm_middle
      rw [← hB'_fl]
      have h1 : (0 :: Bnew.flatten).Perm (0 :: 1 :: B'.flatten) := hBnew_fl.cons 0
      have h3 : ((flattenSegs segPref).map (· + 1) ++ (0 :: Bnew.flatten)).Perm
          ((flattenSegs segPref).map (· + 1) ++ (0 :: 1 :: B'.flatten)) := h1.append_left _
      exact h3.trans List.perm_middle
    · rw [List.map_append, List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · have hpw := h.1.2.1
        rw [List.map_append, List.pairwise_append] at hpw
        simp only [shiftSegs, List.map_map, Function.comp_def, shiftSeg]
        rw [show (fun x : Seg => x.1 + 1) = (· + 1) ∘ Prod.fst from rfl, ← List.map_map]
        exact List.pairwise_map.2 (hpw.1.imp (fun hgt => by omega))
      · intro a ha b hb
        simp only [shiftSegs, List.map_map, Function.comp_def, shiftSeg, List.mem_map] at ha
        obtain ⟨s, hs, rfl⟩ := ha
        simp at hb; subst hb; omega
    · intro s hs
      rw [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · simp only [shiftSegs, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        intro b hb
        simp only [shiftSeg, List.mem_map] at hb
        obtain ⟨b₀, hb₀, rfl⟩ := hb
        have hbv := h.1.2.2.1 s₀ (List.mem_append_left _ hs₀) b₀ hb₀
        refine ⟨by simp [hbv.1], List.pairwise_map.2 (hbv.2.1.imp (fun hlt => by omega)), ?_⟩
        intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
        have := hbv.2.2 x₀ hx₀; simp [shiftSeg]; omega
      · intro b hb
        simp only [Bnew, List.mem_append, List.mem_singleton] at hb
        rcases hb with (hb | rfl) | hb
        · have hb' : b ∈ B' := List.mem_of_mem_take hb
          simp only [B', List.mem_map] at hb'
          obtain ⟨b₀, hb₀, rfl⟩ := hb'
          have hbv := h.1.2.2.1 (0, B) (by simp) b₀ hb₀
          refine ⟨by simp [hbv.1], List.pairwise_map.2 (hbv.2.1.imp (fun hlt => by omega)), ?_⟩
          intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx; omega
        · have hpB : p < B.length := by omega
          have hbv := h.1.2.2.1 (0, B) (by simp) (B[p]'hpB) (List.getElem_mem hpB)
          refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨?_, ?_⟩
            · intro x hx
              simp only [B', List.getElem_map, List.mem_map] at hx
              obtain ⟨x₀, hx₀, rfl⟩ := hx
              have := hB_pos (B[p]'hpB) (List.getElem_mem hpB) x₀ hx₀; omega
            · simp only [B', List.getElem_map]
              exact List.pairwise_map.2 (hbv.2.1.imp (fun hlt => by omega))
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · omega
            · simp only [B', List.getElem_map, List.mem_map] at hx
              obtain ⟨x₀, hx₀, rfl⟩ := hx; omega
        · have hb' : b ∈ B' := List.mem_of_mem_drop hb
          simp only [B', List.mem_map] at hb'
          obtain ⟨b₀, hb₀, rfl⟩ := hb'
          have hbv := h.1.2.2.1 (0, B) (by simp) b₀ hb₀
          refine ⟨by simp [hbv.1], List.pairwise_map.2 (hbv.2.1.imp (fun hlt => by omega)), ?_⟩
          intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx; omega
    · rw [segsDom_append_iff]
      refine ⟨segsDom_shiftSegs hdom_all.1, ?_, ?_⟩
      · rw [segsDom_singleton]
        intro j hj mx hmx b₂ hb₂ x hx
        have hj' : j + 1 < k := by omega
        rw [hget_Bnew j (by omega)] at hmx
        have hmx' : (B'[j]'(by omega)).getLast? = some mx := by
          split_ifs at hmx with heq
          · subst heq
            rw [List.getLast?_cons_of_ne_nil hbp_ne] at hmx
            exact hmx
          · exact hmx
        simp only [B', List.getElem_map] at hmx'
        cases hlast : (B[j]'(by omega)).getLast? with
        | none => simp [List.getLast?_map, hlast] at hmx'
        | some mx0 =>
          rw [List.getLast?_map, hlast] at hmx'
          simp only [Option.map_some, Option.some.injEq] at hmx'
          have hmx0_pos : 1 ≤ mx0 := hB_pos (B[j]'(by omega)) (List.getElem_mem (by omega)) mx0 (List.mem_of_getLast? hlast)
          rw [List.mem_iff_getElem] at hb₂
          obtain ⟨r, hr, rfl⟩ := hb₂
          rw [List.getElem_drop] at hx
          have hjr : j + 1 + r < k := by simp only [List.length_drop] at hr; omega
          rw [hget_Bnew (j + 1 + r) hjr] at hx
          split_ifs at hx with heq
          · rcases List.mem_cons.1 hx with rfl | hx
            · omega
            · simp only [B', List.getElem_map, List.mem_map] at hx
              obtain ⟨x₀, hx₀, rfl⟩ := hx
              have hmem_drop : B[p]'(by omega) ∈ B.drop (j + 1) := by
                rw [List.mem_iff_getElem]
                exact ⟨r, by simp <;> omega, by simp [heq]⟩
              have := (segsDom_singleton 0 B).1 hdom_all.2.1 j (by omega) mx0 hlast (B[p]'(by omega)) hmem_drop x₀ hx₀
              omega
          · simp only [B', List.getElem_map, List.mem_map] at hx
            obtain ⟨x₀, hx₀, rfl⟩ := hx
            have hmem_drop : B[j + 1 + r]'(by omega) ∈ B.drop (j + 1) := by
              rw [List.mem_iff_getElem]
              exact ⟨r, by simp <;> omega, by simp⟩
            have := (segsDom_singleton 0 B).1 hdom_all.2.1 j (by omega) mx0 hlast (B[j + 1 + r]'(by omega)) hmem_drop x₀ hx₀
            omega
      · intro s hs j hj mx hmx x hx
        simp only [shiftSegs, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        simp only [shiftSeg, List.length_map] at hj
        simp only [shiftSeg, List.getElem_map] at hmx
        cases hlast : s₀.2[j].getLast? with
        | none => simp [List.getLast?_map, hlast] at hmx
        | some mx0 =>
          rw [List.getLast?_map, hlast] at hmx
          simp only [Option.map_some, Option.some.injEq] at hmx
          have hmx0_pos : 1 ≤ mx0 := by
            have := (h.1.2.2.1 s₀ (List.mem_append_left _ hs₀) s₀.2[j] (List.getElem_mem _)).2.2 mx0 (List.mem_of_getLast? hlast)
            have := hinit_pos s₀ hs₀; omega
          simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · rw [List.mem_flatten] at hx
            obtain ⟨b', hb', hxb'⟩ := hx
            rw [List.mem_iff_getElem] at hb'
            obtain ⟨r, hr, rfl⟩ := hb'
            rw [hget_Bnew r (by omega)] at hxb'
            have hx_in_or : x = 1 ∨ ∃ x₀ ∈ flattenSegs [(0, B)], x = x₀ + 1 := by
              split_ifs at hxb' with heq
              · rcases List.mem_cons.1 hxb' with rfl | hxb'
                · exact Or.inl rfl
                · simp only [B', List.getElem_map, List.mem_map] at hxb'
                  obtain ⟨x₀, hx₀, rfl⟩ := hxb'
                  exact Or.inr ⟨x₀, by simp [flattenSegs, flattenSeg, List.mem_flatten]; exact Or.inr ⟨B[p]'(by omega), List.getElem_mem (by omega), hx₀⟩, rfl⟩
              · simp only [B', List.getElem_map, List.mem_map] at hxb'
                obtain ⟨x₀, hx₀, rfl⟩ := hxb'
                exact Or.inr ⟨x₀, by simp [flattenSegs, flattenSeg, List.mem_flatten]; exact Or.inr ⟨B[r]'(by omega), List.getElem_mem (by omega), hx₀⟩, rfl⟩
            rcases hx_in_or with rfl | ⟨x₀, hx₀, rfl⟩
            · omega
            · have := hdom_all.2.2 s₀ hs₀ j hj mx0 hlast x₀ hx₀; omega
    · simp [segsLabel, hBnew_len]

lemma expII_mem {n k m j : ℕ} {ss : Segs} (hm : k + 2 ≤ m) (hj : j < k + 1) (h : ss ∈ SegsSet n m) :
    expII k j ss ∈ SegsSet (n + 1) (k + 1) := by
  cases n with
  | zero =>
    cases m with
    | zero => omega
    | succ m' => rw [SegsSet_zero_succ] at h; exact False.elim h
  | succ n =>
    obtain ⟨segPref, B, rfl⟩ := validSegs_last_zero h.1
    have hBlen : B.length = m - 1 := by
      have hl := h.2
      simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hl
      omega
    set B' := B.map (List.map (· + 1))
    have hB'len : B'.length = m - 1 := by simp [B', hBlen]
    set sIdx := B'.length - k - 1
    have hsIdx_eq : sIdx + k + 1 = B'.length := by omega
    have hsj_lt : sIdx + j < B'.length := by omega
    have hgetD : B'.getD (sIdx + j) [] = B'[sIdx + j]'hsj_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsj_lt, Option.getD_some]
    set kept := B'.take sIdx ++ [B'[sIdx + j]'hsj_lt]
    set moved := (B'.drop sIdx).take j ++ B'.drop (sIdx + j + 1)
    have hexp : expII k j (segPref ++ [(0, B)]) = shiftSegs segPref ++ [(1, kept), (0, moved)] := by
      rw [expII_append]; dsimp only; rw [hgetD]
    rw [hexp]
    have hkept_len : kept.length = sIdx + 1 := by
      simp only [kept, List.length_append, List.length_take, List.length_singleton]; omega
    have hmoved_len : moved.length = k := by
      simp only [moved, List.length_append, List.length_take, List.length_drop]; omega
    have hB'_split : B' = B'.take sIdx ++ (B'.drop sIdx).take j ++ [B'[sIdx + j]'hsj_lt] ++ B'.drop (sIdx + j + 1) := by
      calc B' = B'.take sIdx ++ B'.drop sIdx := (List.take_append_drop sIdx B').symm
        _ = B'.take sIdx ++ ((B'.drop sIdx).take j ++ (B'.drop sIdx).drop j) := by rw [List.take_append_drop j (B'.drop sIdx)]
        _ = B'.take sIdx ++ ((B'.drop sIdx).take j ++ B'.drop (sIdx + j)) := by rw [List.drop_drop]
        _ = B'.take sIdx ++ ((B'.drop sIdx).take j ++ (B'[sIdx + j]'hsj_lt :: B'.drop (sIdx + j + 1))) := by
              rw [List.drop_eq_getElem_cons hsj_lt]
        _ = B'.take sIdx ++ (B'.drop sIdx).take j ++ [B'[sIdx + j]'hsj_lt] ++ B'.drop (sIdx + j + 1) := by
              simp [List.append_assoc]
    have hkm_perm : (kept ++ moved).Perm B' := by
      conv_rhs => rw [hB'_split]
      simp only [kept, moved, List.append_assoc]
      apply List.Perm.append_left
      have hsw : ([B'[sIdx + j]'hsj_lt] ++ (B'.drop sIdx).take j).Perm ((B'.drop sIdx).take j ++ [B'[sIdx + j]'hsj_lt]) :=
        List.perm_append_comm
      simpa [List.append_assoc] using hsw.append_right (B'.drop (sIdx + j + 1))
    obtain ⟨hinit_pos, hinit_fl_pos, hB_pos⟩ := validSegs_init_pos h.1
    have hdom_all := (segsDom_append_iff segPref [(0, B)]).1 h.1.2.2.2
    have hkept_mem : ∀ b ∈ kept, b ∈ B' := by
      intro b hb
      simp only [kept, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact List.mem_of_mem_take hb
      · exact List.getElem_mem hsj_lt
    have hmoved_mem : ∀ b ∈ moved, b ∈ B' := by
      intro b hb
      simp only [moved, List.mem_append] at hb
      rcases hb with hb | hb
      · exact List.mem_of_mem_drop (List.mem_of_mem_take hb)
      · exact List.mem_of_mem_drop hb
    have hget_moved : ∀ r (hr : r < k),
        moved[r]'(by omega) = if r < j then B'[sIdx + r]'(by omega) else B'[sIdx + r + 1]'(by omega) := by
      intro r hr
      have hlt_take : ((B'.drop sIdx).take j).length = j := by
        simp only [List.length_take, List.length_drop]; omega
      by_cases hrj : r < j
      · simp only [hrj, ↓reduceIte, moved]
        rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_drop]
      · simp only [hrj, ↓reduceIte, moved]
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · apply perm_insert_zero_shift h.1.1
      rw [flattenSegs_append, flattenSegs_append, flattenSegs_shiftSegs]
      simp only [flattenSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        flattenSeg, List.map_append, List.map_cons]
      have hB'_fl : B'.flatten = B.flatten.map (· + 1) := by simp [B', List.map_flatten]
      have hkm_fl : (kept.flatten ++ moved.flatten).Perm B'.flatten := by
        rw [← List.flatten_append]; exact perm_flatten_of_perm hkm_perm
      rw [← hB'_fl]
      have h1 : (1 :: kept.flatten ++ (0 :: moved.flatten)).Perm (0 :: 1 :: (kept.flatten ++ moved.flatten)) := by
        have ha : (1 :: kept.flatten ++ (0 :: moved.flatten)).Perm (0 :: (1 :: kept.flatten ++ moved.flatten)) :=
          List.perm_middle
        simpa [List.cons_append] using ha
      have h2 : (0 :: 1 :: (kept.flatten ++ moved.flatten)).Perm (0 :: 1 :: B'.flatten) :=
        (hkm_fl.cons 1).cons 0
      have h3 : ((flattenSegs segPref).map (· + 1) ++ (1 :: kept.flatten ++ (0 :: moved.flatten))).Perm
          ((flattenSegs segPref).map (· + 1) ++ (0 :: 1 :: B'.flatten)) :=
        (h1.trans h2).append_left _
      exact h3.trans List.perm_middle
    · rw [List.map_append, List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · have hpw := h.1.2.1
        rw [List.map_append, List.pairwise_append] at hpw
        simp only [shiftSegs, List.map_map, Function.comp_def, shiftSeg]
        rw [show (fun x : Seg => x.1 + 1) = (· + 1) ∘ Prod.fst from rfl, ← List.map_map]
        exact List.pairwise_map.2 (hpw.1.imp (fun hgt => by omega))
      · intro a ha b hb
        simp only [shiftSegs, List.map_map, Function.comp_def, shiftSeg, List.mem_map] at ha
        obtain ⟨s, hs, rfl⟩ := ha
        have hs1 := hinit_pos s hs
        simp at hb; rcases hb with rfl | rfl <;> omega
    · intro s hs
      rw [List.mem_append] at hs
      rcases hs with hs | hs
      · simp only [shiftSegs, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        intro b hb
        simp only [shiftSeg, List.mem_map] at hb
        obtain ⟨b₀, hb₀, rfl⟩ := hb
        have hbv := h.1.2.2.1 s₀ (List.mem_append_left _ hs₀) b₀ hb₀
        refine ⟨by simp [hbv.1], List.pairwise_map.2 (hbv.2.1.imp (fun hlt => by omega)), ?_⟩
        intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
        have := hbv.2.2 x₀ hx₀; simp [shiftSeg]; omega
      · simp at hs
        rcases hs with rfl | rfl
        · intro b hb
          have hb' := hkept_mem b hb
          simp only [B', List.mem_map] at hb'
          obtain ⟨b₀, hb₀, rfl⟩ := hb'
          have hbv := h.1.2.2.1 (0, B) (by simp) b₀ hb₀
          refine ⟨by simp [hbv.1], List.pairwise_map.2 (hbv.2.1.imp (fun hlt => by omega)), ?_⟩
          intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
          have := hB_pos b₀ hb₀ x₀ hx₀; omega
        · intro b hb
          have hb' := hmoved_mem b hb
          simp only [B', List.mem_map] at hb'
          obtain ⟨b₀, hb₀, rfl⟩ := hb'
          have hbv := h.1.2.2.1 (0, B) (by simp) b₀ hb₀
          refine ⟨by simp [hbv.1], List.pairwise_map.2 (hbv.2.1.imp (fun hlt => by omega)), ?_⟩
          intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx; omega
    · rw [segsDom_append_iff]
      refine ⟨segsDom_shiftSegs hdom_all.1, ?_, ?_⟩
      · simp only [segsDom, and_true]
        refine ⟨?_, ?_⟩
        · intro r hr mx hmx
          have hr_sIdx : r < sIdx := by omega
          have hkept_r : kept[r]'(by omega) = B'[r]'(by omega) := by
            simp only [kept]
            rw [List.getElem_append_left (by simp <;> omega), List.getElem_take]
          rw [hkept_r] at hmx
          simp only [B', List.getElem_map] at hmx
          cases hlast : (B[r]'(by omega)).getLast? with
          | none => simp [List.getLast?_map, hlast] at hmx
          | some mx0 =>
            rw [List.getLast?_map, hlast] at hmx
            simp only [Option.map_some, Option.some.injEq] at hmx
            have hmx0_pos : 1 ≤ mx0 := hB_pos (B[r]'(by omega)) (List.getElem_mem (by omega)) mx0 (List.mem_of_getLast? hlast)
            constructor
            · intro b₂ hb₂ x hx
              rw [List.mem_iff_getElem] at hb₂
              obtain ⟨t, ht, rfl⟩ := hb₂
              rw [List.getElem_drop] at hx
              have hrt : r + 1 + t < kept.length := by simp only [List.length_drop] at ht; omega
              have hidx_gt : ∃ q, ∃ (hq_lt : q < B.length), r < q ∧ kept[r + 1 + t]'hrt = (B[q]'hq_lt).map (· + 1) := by
                by_cases hlt_s : r + 1 + t < sIdx
                · refine ⟨r + 1 + t, by omega, by omega, ?_⟩
                  simp only [kept, B']
                  rw [List.getElem_append_left (by simp <;> omega), List.getElem_take, List.getElem_map]
                · have heq_s : r + 1 + t = sIdx := by omega
                  refine ⟨sIdx + j, by omega, by omega, ?_⟩
                  simp only [kept, B']
                  rw [List.getElem_append_right (by simp <;> omega)]
                  simp [heq_s]
              obtain ⟨q, hq_lt, hq_gt, hq_eq⟩ := hidx_gt
              rw [hq_eq, List.mem_map] at hx
              obtain ⟨x₀, hx₀, rfl⟩ := hx
              have hmem_drop : B[q]'hq_lt ∈ B.drop (r + 1) := by
                rw [List.mem_iff_getElem]
                exact ⟨q - (r + 1), by simp <;> omega, by simp; congr 1; omega⟩
              have := (segsDom_singleton 0 B).1 hdom_all.2.1 r (by omega) mx0 hlast (B[q]'hq_lt) hmem_drop x₀ hx₀
              omega
            · intro x hx
              simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.mem_cons] at hx
              rcases hx with rfl | hx
              · omega
              · rw [List.mem_flatten] at hx
                obtain ⟨b₂, hb₂, hxb₂⟩ := hx
                rw [List.mem_iff_getElem] at hb₂
                obtain ⟨t, ht, rfl⟩ := hb₂
                rw [hget_moved t (by omega)] at hxb₂
                have hidx_gt : ∃ q, ∃ (hq_lt : q < B.length), r < q ∧ x ∈ (B[q]'hq_lt).map (· + 1) := by
                  split_ifs at hxb₂ with htj
                  · exact ⟨sIdx + t, by omega, by omega, by simpa [B'] using hxb₂⟩
                  · exact ⟨sIdx + t + 1, by omega, by omega, by simpa [B'] using hxb₂⟩
                obtain ⟨q, hq_lt, hq_gt, hxq⟩ := hidx_gt
                rw [List.mem_map] at hxq
                obtain ⟨x₀, hx₀, rfl⟩ := hxq
                have hmem_drop : B[q]'hq_lt ∈ B.drop (r + 1) := by
                  rw [List.mem_iff_getElem]
                  exact ⟨q - (r + 1), by simp <;> omega, by simp; congr 1; omega⟩
                have := (segsDom_singleton 0 B).1 hdom_all.2.1 r (by omega) mx0 hlast (B[q]'hq_lt) hmem_drop x₀ hx₀
                omega
        · intro r hr mx hmx
          refine ⟨?_, fun x hx => by simp [flattenSegs] at hx⟩
          have hr' : r + 1 < k := by omega
          rw [hget_moved r (by omega)] at hmx
          have hsrc : ∃ q₁, ∃ (hq₁_lt : q₁ < B.length), (r < j → q₁ = sIdx + r) ∧ (¬ r < j → q₁ = sIdx + r + 1) ∧
              ((B[q₁]'hq₁_lt).map (· + 1)).getLast? = some mx := by
            split_ifs at hmx with hrj
            · exact ⟨sIdx + r, by omega, fun _ => rfl, fun h => absurd hrj h, by simpa [B'] using hmx⟩
            · exact ⟨sIdx + r + 1, by omega, fun h => absurd h hrj, fun _ => rfl, by simpa [B'] using hmx⟩
          obtain ⟨q₁, hq₁_lt, hq₁_ltj, hq₁_gej, hmx'⟩ := hsrc
          cases hlast : (B[q₁]'hq₁_lt).getLast? with
          | none => simp [List.getLast?_map, hlast] at hmx'
          | some mx0 =>
            rw [List.getLast?_map, hlast] at hmx'
            simp only [Option.map_some, Option.some.injEq] at hmx'
            intro b₂ hb₂ x hx
            rw [List.mem_iff_getElem] at hb₂
            obtain ⟨t, ht, rfl⟩ := hb₂
            rw [List.getElem_drop] at hx
            have hrt : r + 1 + t < k := by simp only [List.length_drop] at ht; omega
            rw [hget_moved (r + 1 + t) hrt] at hx
            have hsrc2 : ∃ q₂, ∃ (hq₂_lt : q₂ < B.length), q₁ < q₂ ∧ x ∈ (B[q₂]'hq₂_lt).map (· + 1) := by
              split_ifs at hx with htj
              · have hrj : r < j := by omega
                have hq1 := hq₁_ltj hrj
                exact ⟨sIdx + (r + 1 + t), by omega, by omega, by simpa [B'] using hx⟩
              · by_cases hrj : r < j
                · have hq1 := hq₁_ltj hrj
                  exact ⟨sIdx + (r + 1 + t) + 1, by omega, by omega, by simpa [B'] using hx⟩
                · have hq1 := hq₁_gej hrj
                  exact ⟨sIdx + (r + 1 + t) + 1, by omega, by omega, by simpa [B'] using hx⟩
            obtain ⟨q₂, hq₂_lt, hq₂_gt, hxq₂⟩ := hsrc2
            rw [List.mem_map] at hxq₂
            obtain ⟨x₀, hx₀, rfl⟩ := hxq₂
            have hmem_drop : B[q₂]'hq₂_lt ∈ B.drop (q₁ + 1) := by
              rw [List.mem_iff_getElem]
              exact ⟨q₂ - (q₁ + 1), by simp <;> omega, by simp; congr 1; omega⟩
            have := (segsDom_singleton 0 B).1 hdom_all.2.1 q₁ (by omega) mx0 hlast (B[q₂]'hq₂_lt) hmem_drop x₀ hx₀
            omega
      · intro s hs r hr mx hmx x hx
        simp only [shiftSegs, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        simp only [shiftSeg, List.length_map] at hr
        simp only [shiftSeg, List.getElem_map] at hmx
        cases hlast : s₀.2[r].getLast? with
        | none => simp [List.getLast?_map, hlast] at hmx
        | some mx0 =>
          rw [List.getLast?_map, hlast] at hmx
          simp only [Option.map_some, Option.some.injEq] at hmx
          have hmx0_pos : 1 ≤ mx0 := by
            have := (h.1.2.2.1 s₀ (List.mem_append_left _ hs₀) s₀.2[r] (List.getElem_mem _)).2.2 mx0 (List.mem_of_getLast? hlast)
            have := hinit_pos s₀ hs₀; omega
          simp only [flattenSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            flattenSeg, List.mem_append, List.mem_cons] at hx
          have hx_in_or : x = 0 ∨ x = 1 ∨ ∃ x₀ ∈ flattenSegs [(0, B)], x = x₀ + 1 := by
            rcases hx with (rfl | hx) | (rfl | hx)
            · exact Or.inr (Or.inl rfl)
            · rw [List.mem_flatten] at hx
              obtain ⟨b', hb', hxb'⟩ := hx
              have hbB' := hkept_mem b' hb'
              simp only [B', List.mem_map] at hbB'
              obtain ⟨b₀, hb₀, rfl⟩ := hbB'
              rw [List.mem_map] at hxb'; obtain ⟨x₀, hx₀, rfl⟩ := hxb'
              exact Or.inr (Or.inr ⟨x₀, by simp [flattenSegs, flattenSeg, List.mem_flatten]; exact Or.inr ⟨b₀, hb₀, hx₀⟩, rfl⟩)
            · exact Or.inl rfl
            · rw [List.mem_flatten] at hx
              obtain ⟨b', hb', hxb'⟩ := hx
              have hbB' := hmoved_mem b' hb'
              simp only [B', List.mem_map] at hbB'
              obtain ⟨b₀, hb₀, rfl⟩ := hbB'
              rw [List.mem_map] at hxb'; obtain ⟨x₀, hx₀, rfl⟩ := hxb'
              exact Or.inr (Or.inr ⟨x₀, by simp [flattenSegs, flattenSeg, List.mem_flatten]; exact Or.inr ⟨b₀, hb₀, hx₀⟩, rfl⟩)
          rcases hx_in_or with rfl | rfl | ⟨x₀, hx₀, rfl⟩
          · omega
          · omega
          · have := hdom_all.2.2 s₀ hs₀ r hr mx0 hlast x₀ hx₀; omega
    · simp [segsLabel, hmoved_len]


-- Helper: cancel map (· + 1) on List.Perm
lemma perm_of_map_add_one {l₁ l₂ : List ℕ} (h : (l₁.map (· + 1)).Perm (l₂.map (· + 1))) :
    l₁.Perm l₂ := by
  have h1 := h.map (· - 1)
  simpa [List.map_map, Function.comp_def] using h1

lemma map_add_one_inj {l₁ l₂ : List ℕ} (h : l₁.map (· + 1) = l₂.map (· + 1)) : l₁ = l₂ := by
  have h1 := congrArg (List.map (· - 1)) h
  simpa [List.map_map, Function.comp_def] using h1

lemma map_map_add_one_inj {B₁ B₂ : List (List ℕ)}
    (h : B₁.map (List.map (· + 1)) = B₂.map (List.map (· + 1))) : B₁ = B₂ := by
  have h1 := congrArg (List.map (List.map (· - 1))) h
  have hid : ∀ B : List (List ℕ), (B.map (List.map (· + 1))).map (List.map (· - 1)) = B := by
    intro B; induction B with
    | nil => rfl
    | cons b rest ih => simp [List.map_map, Function.comp_def, ih]
  rw [hid, hid] at h1
  exact h1

lemma shiftSegs_inj {a b : Segs} (h : shiftSegs a = shiftSegs b) : a = b := by
  have h1 := congrArg unshiftSegs h
  rwa [unshiftSegs_shiftSegs, unshiftSegs_shiftSegs] at h1

-- Injectivity of expIV, expI, expIII, expII
lemma expIV_injOn (n k : ℕ) : Set.InjOn expIV (SegsSet n k) := by
  intro ss₁ h₁ ss₂ h₂ heq
  cases n with
  | zero =>
    cases k with
    | zero =>
      rw [SegsSet_zero_zero, Set.mem_singleton_iff] at h₁ h₂
      exact h₁.trans h₂.symm
    | succ k => rw [SegsSet_zero_succ] at h₁; exact False.elim h₁
  | succ n =>
    obtain ⟨segPref₁, B₁, rfl⟩ := validSegs_last_zero h₁.1
    obtain ⟨segPref₂, B₂, rfl⟩ := validSegs_last_zero h₂.1
    simp only [expIV, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.reverse_reverse] at heq
    have hsplit := List.append_inj_right' heq rfl
    have hpref := List.append_inj_left' heq rfl
    have hsegPref : segPref₁ = segPref₂ := shiftSegs_inj hpref
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hsplit
    have hB : B₁ = B₂ := map_map_add_one_inj (List.append_cancel_right hsplit)
    rw [hsegPref, hB]

lemma expI_injOn (n k : ℕ) : Set.InjOn expI (SegsSet n (k + 1)) := by
  intro ss₁ h₁ ss₂ h₂ heq
  cases n with
  | zero => rw [SegsSet_zero_succ] at h₁; exact False.elim h₁
  | succ n =>
    obtain ⟨segPref₁, B₁, rfl⟩ := validSegs_last_zero h₁.1
    obtain ⟨segPref₂, B₂, rfl⟩ := validSegs_last_zero h₂.1
    simp only [expI, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.reverse_reverse] at heq
    have hsplit := List.append_inj_right' heq rfl
    have hpref := List.append_inj_left' heq rfl
    have hsegPref : segPref₁ = segPref₂ := shiftSegs_inj hpref
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hsplit
    have hB : B₁ = B₂ := map_map_add_one_inj hsplit
    rw [hsegPref, hB]

lemma expIII_params_unique {n k p₁ p₂ : ℕ} {ss₁ ss₂ : Segs}
    (hp₁ : p₁ < k) (hp₂ : p₂ < k)
    (h₁ : ss₁ ∈ SegsSet n (k + 1)) (h₂ : ss₂ ∈ SegsSet n (k + 1))
    (heq : expIII p₁ ss₁ = expIII p₂ ss₂) : p₁ = p₂ ∧ ss₁ = ss₂ := by
  cases n with
  | zero => rw [SegsSet_zero_succ] at h₁; exact False.elim h₁
  | succ n =>
    obtain ⟨segPref₁, B₁, rfl⟩ := validSegs_last_zero h₁.1
    obtain ⟨segPref₂, B₂, rfl⟩ := validSegs_last_zero h₂.1
    have hB₁_len : B₁.length = k := by
      have hl := h₁.2
      simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hl; omega
    have hB₂_len : B₂.length = k := by
      have hl := h₂.2
      simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hl; omega
    set B₁' := B₁.map (List.map (· + 1))
    set B₂' := B₂.map (List.map (· + 1))
    have hgetD₁ : B₁'.getD p₁ [] = B₁'[p₁]'(by simp [B₁', hB₁_len] <;> omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [B₁', hB₁_len] <;> omega), Option.getD_some]
    have hgetD₂ : B₂'.getD p₂ [] = B₂'[p₂]'(by simp [B₂', hB₂_len] <;> omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [B₂', hB₂_len] <;> omega), Option.getD_some]
    have hexp₁ : expIII p₁ (segPref₁ ++ [(0, B₁)]) =
        shiftSegs segPref₁ ++ [(0, B₁'.take p₁ ++ [1 :: B₁'[p₁]'(by simp [B₁', hB₁_len] <;> omega)] ++ B₁'.drop (p₁ + 1))] := by
      rw [expIII_append]; dsimp only; rw [hgetD₁]
    have hexp₂ : expIII p₂ (segPref₂ ++ [(0, B₂)]) =
        shiftSegs segPref₂ ++ [(0, B₂'.take p₂ ++ [1 :: B₂'[p₂]'(by simp [B₂', hB₂_len] <;> omega)] ++ B₂'.drop (p₂ + 1))] := by
      rw [expIII_append]; dsimp only; rw [hgetD₂]
    rw [hexp₁, hexp₂] at heq
    have hpref := List.append_inj_left' heq rfl
    have hlast := List.append_inj_right' heq rfl
    have hsegPref : segPref₁ = segPref₂ := shiftSegs_inj hpref
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hlast
    set M₁ := B₁'.take p₁ ++ [1 :: B₁'[p₁]'(by simp [B₁', hB₁_len] <;> omega)] ++ B₁'.drop (p₁ + 1)
    set M₂ := B₂'.take p₂ ++ [1 :: B₂'[p₂]'(by simp [B₂', hB₂_len] <;> omega)] ++ B₂'.drop (p₂ + 1)
    have hM₁_len : M₁.length = k := by simp [M₁, B₁', hB₁_len]; omega
    have hM₂_len : M₂.length = k := by simp [M₂, B₂', hB₂_len]; omega
    have h1_not_B₁' : ∀ b ∈ B₁', 1 ∉ b := by
      intro b hb h1
      simp only [B₁', List.mem_map] at hb; obtain ⟨b₀, hb₀, rfl⟩ := hb
      rw [List.mem_map] at h1; obtain ⟨x₀, hx₀, hx1⟩ := h1
      have := (validSegs_init_pos h₁.1).2.2 b₀ hb₀ x₀ hx₀; omega
    have h1_not_B₂' : ∀ b ∈ B₂', 1 ∉ b := by
      intro b hb h1
      simp only [B₂', List.mem_map] at hb; obtain ⟨b₀, hb₀, rfl⟩ := hb
      rw [List.mem_map] at h1; obtain ⟨x₀, hx₀, hx1⟩ := h1
      have := (validSegs_init_pos h₂.1).2.2 b₀ hb₀ x₀ hx₀; omega
    have hp_eq : p₁ = p₂ := by
      by_contra hne
      have hM₁_p₁ : M₁[p₁]'(by omega) = 1 :: B₁'[p₁]'(by simp [B₁', hB₁_len] <;> omega) := by
        simp only [M₁]
        rw [List.getElem_append_left (by simp [B₁', hB₁_len] <;> omega),
            List.getElem_append_right (by simp [B₁', hB₁_len] <;> omega)]
        have hlen_tk : (B₁'.take p₁).length = p₁ := by simp [B₁', hB₁_len] <;> omega
        simp only [hlen_tk, Nat.sub_self, List.getElem_singleton]
      have h1_in : 1 ∈ M₂[p₁]'(by omega) := by
        have hMeq : M₁[p₁]'(by omega) = M₂[p₁]'(by omega) := by simp [hlast]
        rw [← hMeq, hM₁_p₁]; exact List.mem_cons_self
      have hM₂_p₁ : M₂[p₁]'(by omega) ∈ B₂' := by
        simp only [M₂]
        by_cases hlt : p₁ < p₂
        · rw [List.getElem_append_left (by simp [B₂', hB₂_len] <;> omega),
              List.getElem_append_left (by simp [B₂', hB₂_len] <;> omega), List.getElem_take]
          exact List.getElem_mem _
        · rw [List.getElem_append_right (by simp [B₂', hB₂_len] <;> omega), List.getElem_drop]
          exact List.getElem_mem _
      exact h1_not_B₂' _ hM₂_p₁ h1_in
    subst hp_eq
    have hB'_eq : B₁' = B₂' := by
      apply List.ext_getElem (by simp [B₁', B₂', hB₁_len, hB₂_len])
      intro i hi₁ hi₂
      have hMi : M₁[i]'(by simp [B₁', hB₁_len] at hi₁; omega) = M₂[i]'(by simp [B₂', hB₂_len] at hi₂; omega) := by
        simp [hlast]
      by_cases hlt : i < p₁
      · simp only [M₁, M₂] at hMi
        rw [List.getElem_append_left (by simp [B₁', hB₁_len] <;> omega),
            List.getElem_append_left (by simp [B₁', hB₁_len] <;> omega), List.getElem_take,
            List.getElem_append_left (by simp [B₂', hB₂_len] <;> omega),
            List.getElem_append_left (by simp [B₂', hB₂_len] <;> omega), List.getElem_take] at hMi
        exact hMi
      · have hi_k : i < k := by simp [B₁', hB₁_len] at hi₁; exact hi₁
        by_cases heq_i : i = p₁
        · subst heq_i
          have h1 : M₁[i]'(by omega) = 1 :: B₁'[i]'(by simp [B₁', hB₁_len] <;> omega) := by
            simp only [M₁]; rw [List.getElem_append_left (by simp [B₁', hB₁_len] <;> omega), List.getElem_append_right (by simp [B₁', hB₁_len] <;> omega)]
            have hlen_tk : (B₁'.take i).length = i := by simp [B₁', hB₁_len] <;> omega
            simp only [hlen_tk, Nat.sub_self, List.getElem_singleton]
          have h2 : M₂[i]'(by omega) = 1 :: B₂'[i]'(by simp [B₂', hB₂_len] <;> omega) := by
            simp only [M₂]; rw [List.getElem_append_left (by simp [B₂', hB₂_len] <;> omega), List.getElem_append_right (by simp [B₂', hB₂_len] <;> omega)]
            have hlen_tk : (B₂'.take i).length = i := by simp [B₂', hB₂_len] <;> omega
            simp only [hlen_tk, Nat.sub_self, List.getElem_singleton]
          rw [h1, h2] at hMi; exact (List.cons.inj hMi).2
        · simp only [M₁, M₂] at hMi
          rw [List.getElem_append_right (by simp [B₁', hB₁_len] <;> omega), List.getElem_drop,
              List.getElem_append_right (by simp [B₂', hB₂_len] <;> omega), List.getElem_drop] at hMi
          have he1 : p₁ + 1 + (i - (B₁'.take p₁ ++ [1 :: B₁'[p₁]'(by simp [B₁', hB₁_len] <;> omega)]).length) = i := by
            simp [B₁', hB₁_len]; omega
          have he2 : p₁ + 1 + (i - (B₂'.take p₁ ++ [1 :: B₂'[p₁]'(by simp [B₂', hB₂_len] <;> omega)]).length) = i := by
            simp [B₂', hB₂_len]; omega
          have hMi' : B₁'[p₁ + 1 + (i - (B₁'.take p₁ ++ [1 :: B₁'[p₁]'(by simp [B₁', hB₁_len] <;> omega)]).length)]'(by omega) =
              B₂'[p₁ + 1 + (i - (B₂'.take p₁ ++ [1 :: B₂'[p₁]'(by simp [B₂', hB₂_len] <;> omega)]).length)]'(by omega) := hMi
          simpa only [he1, he2] using hMi'
    exact ⟨rfl, by rw [hsegPref, map_map_add_one_inj hB'_eq]⟩

lemma expII_params_unique {n k m₁ m₂ j₁ j₂ : ℕ} {ss₁ ss₂ : Segs}
    (hm₁ : k + 2 ≤ m₁) (hm₂ : k + 2 ≤ m₂)
    (hj₁ : j₁ < k + 1) (hj₂ : j₂ < k + 1)
    (h₁ : ss₁ ∈ SegsSet n m₁) (h₂ : ss₂ ∈ SegsSet n m₂)
    (heq : expII k j₁ ss₁ = expII k j₂ ss₂) : m₁ = m₂ ∧ j₁ = j₂ ∧ ss₁ = ss₂ := by
  cases n with
  | zero =>
    cases m₁ with
    | zero => omega
    | succ m₁' => rw [SegsSet_zero_succ] at h₁; exact False.elim h₁
  | succ n =>
    obtain ⟨segPref₁, B₁, rfl⟩ := validSegs_last_zero h₁.1
    obtain ⟨segPref₂, B₂, rfl⟩ := validSegs_last_zero h₂.1
    have hB₁_len : B₁.length = m₁ - 1 := by
      have hl := h₁.2
      simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hl; omega
    have hB₂_len : B₂.length = m₂ - 1 := by
      have hl := h₂.2
      simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hl; omega
    set B₁' := B₁.map (List.map (· + 1))
    set B₂' := B₂.map (List.map (· + 1))
    set sIdx₁ := B₁'.length - k - 1
    set sIdx₂ := B₂'.length - k - 1
    have hsj₁ : sIdx₁ + j₁ < B₁'.length := by simp [sIdx₁, B₁', hB₁_len] <;> omega
    have hsj₂ : sIdx₂ + j₂ < B₂'.length := by simp [sIdx₂, B₂', hB₂_len] <;> omega
    have hgetD₁ : B₁'.getD (sIdx₁ + j₁) [] = B₁'[sIdx₁ + j₁]'hsj₁ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsj₁, Option.getD_some]
    have hgetD₂ : B₂'.getD (sIdx₂ + j₂) [] = B₂'[sIdx₂ + j₂]'hsj₂ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsj₂, Option.getD_some]
    set kept₁ := B₁'.take sIdx₁ ++ [B₁'[sIdx₁ + j₁]'hsj₁]
    set moved₁ := (B₁'.drop sIdx₁).take j₁ ++ B₁'.drop (sIdx₁ + j₁ + 1)
    set kept₂ := B₂'.take sIdx₂ ++ [B₂'[sIdx₂ + j₂]'hsj₂]
    set moved₂ := (B₂'.drop sIdx₂).take j₂ ++ B₂'.drop (sIdx₂ + j₂ + 1)
    have hexp₁ : expII k j₁ (segPref₁ ++ [(0, B₁)]) = shiftSegs segPref₁ ++ [(1, kept₁), (0, moved₁)] := by
      rw [expII_append]; dsimp only; rw [hgetD₁]
    have hexp₂ : expII k j₂ (segPref₂ ++ [(0, B₂)]) = shiftSegs segPref₂ ++ [(1, kept₂), (0, moved₂)] := by
      rw [expII_append]; dsimp only; rw [hgetD₂]
    rw [hexp₁, hexp₂] at heq
    have hpref := List.append_inj_left' heq rfl
    have htail := List.append_inj_right' heq rfl
    have hsegPref : segPref₁ = segPref₂ := shiftSegs_inj hpref
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at htail
    obtain ⟨hkept_eq, hmoved_eq⟩ := htail
    have hm_eq : m₁ = m₂ := by
      have hkl := congrArg List.length hkept_eq
      simp only [kept₁, kept₂, List.length_append, List.length_take, List.length_singleton,
        sIdx₁, sIdx₂, B₁', B₂', List.length_map, hB₁_len, hB₂_len] at hkl
      omega
    subst hm_eq
    have hsIdx_eq : sIdx₁ = sIdx₂ := by simp [sIdx₁, sIdx₂, B₁', B₂', hB₁_len, hB₂_len]
    have hbstar_eq : B₁'[sIdx₁ + j₁]'hsj₁ = B₂'[sIdx₂ + j₂]'hsj₂ := by
      have hgl := congrArg List.getLast? hkept_eq
      simpa [kept₁, kept₂] using hgl
    have hj_eq : j₁ = j₂ := by
      -- Compare last element mx* of b* = B₁'[sIdx₁ + j₁] = B₂'[sIdx₂ + j₂] with moved[min j₁ j₂]
      have hbstar_ne : B₁'[sIdx₁ + j₁]'hsj₁ ≠ [] := by
        have := (h₁.1.2.2.1 (0, B₁) (by simp) (B₁[sIdx₁ + j₁]'(by simp [B₁'] at hsj₁; exact hsj₁)) (List.getElem_mem _)).1
        simp [B₁', this]
      obtain ⟨mx, hmx₁⟩ : ∃ mx, (B₁'[sIdx₁ + j₁]'hsj₁).getLast? = some mx :=
        Option.ne_none_iff_exists'.1 (by simp [List.getLast?_eq_none_iff, hbstar_ne])
      have hmx₂ : (B₂'[sIdx₂ + j₂]'hsj₂).getLast? = some mx := by rwa [← hbstar_eq]
      have hdom₁ := (segsDom_singleton 0 B₁).1 ((segsDom_append_iff segPref₁ [(0, B₁)]).1 h₁.1.2.2.2).2.1
      have hdom₂ := (segsDom_singleton 0 B₂).1 ((segsDom_append_iff segPref₂ [(0, B₂)]).1 h₂.1.2.2.2).2.1
      have hdom₁' : ∀ a b (ha : a < B₁'.length) (hb : b < B₁'.length), a < b →
          ∀ mxa mxb, (B₁'[a]'ha).getLast? = some mxa → (B₁'[b]'hb).getLast? = some mxb → mxb < mxa := by
        intro a b ha hb hab mxa mxb hma hmb
        simp only [B₁', List.getElem_map] at hma hmb
        cases h1a : (B₁[a]'(by simp [B₁'] at ha; exact ha)).getLast? with
        | none => simp [List.getLast?_map, h1a] at hma
        | some a0 =>
          rw [List.getLast?_map, h1a] at hma; simp at hma
          cases h1b : (B₁[b]'(by simp [B₁'] at hb; exact hb)).getLast? with
          | none => simp [List.getLast?_map, h1b] at hmb
          | some b0 =>
            rw [List.getLast?_map, h1b] at hmb; simp at hmb
            have hmem : B₁[b]'(by simp [B₁'] at hb; exact hb) ∈ B₁.drop (a + 1) := by
              rw [List.mem_iff_getElem]
              exact ⟨b - (a + 1), by simp [B₁'] at hb; simp; omega, by simp; congr 1; omega⟩
            have := hdom₁ a (by simp [B₁'] at hb; omega) a0 h1a _ hmem b0 (List.mem_of_getLast? h1b)
            omega
      have hdom₂' : ∀ a b (ha : a < B₂'.length) (hb : b < B₂'.length), a < b →
          ∀ mxa mxb, (B₂'[a]'ha).getLast? = some mxa → (B₂'[b]'hb).getLast? = some mxb → mxb < mxa := by
        intro a b ha hb hab mxa mxb hma hmb
        simp only [B₂', List.getElem_map] at hma hmb
        cases h2a : (B₂[a]'(by simp [B₂'] at ha; exact ha)).getLast? with
        | none => simp [List.getLast?_map, h2a] at hma
        | some a0 =>
          rw [List.getLast?_map, h2a] at hma; simp at hma
          cases h2b : (B₂[b]'(by simp [B₂'] at hb; exact hb)).getLast? with
          | none => simp [List.getLast?_map, h2b] at hmb
          | some b0 =>
            rw [List.getLast?_map, h2b] at hmb; simp at hmb
            have hmem : B₂[b]'(by simp [B₂'] at hb; exact hb) ∈ B₂.drop (a + 1) := by
              rw [List.mem_iff_getElem]
              exact ⟨b - (a + 1), by simp [B₂'] at hb; simp; omega, by simp; congr 1; omega⟩
            have := hdom₂ a (by simp [B₂'] at hb; omega) a0 h2a _ hmem b0 (List.mem_of_getLast? h2b)
            omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- Look at moved₁[j₁] = moved₂[j₁]: in moved₁ it's B₁'[sIdx₁ + j₁ + 1] (< mx), in moved₂ it's B₂'[sIdx₂ + j₁] (> mx)
        have hlen₁ : moved₁.length = k := by simp [moved₁, sIdx₁, B₁', hB₁_len]; omega
        have hlen₂ : moved₂.length = k := by simp [moved₂, sIdx₂, B₂', hB₂_len]; omega
        have hj₁_lt_k : j₁ < k := by omega
        have h1 : moved₁[j₁]'(by omega) = B₁'[sIdx₁ + j₁ + 1]'(by simp [sIdx₁, B₁', hB₁_len] <;> omega) := by
          simp only [moved₁]
          rw [List.getElem_append_right (by simp [sIdx₁, B₁', hB₁_len] <;> omega), List.getElem_drop]
          have hlen_t : ((B₁'.drop sIdx₁).take j₁).length = j₁ := by simp [sIdx₁, B₁', hB₁_len] <;> omega
          simp only [hlen_t, Nat.sub_self, Nat.add_zero]
        have h2 : moved₂[j₁]'(by omega) = B₂'[sIdx₂ + j₁]'(by simp [sIdx₂, B₂', hB₂_len] <;> omega) := by
          simp only [moved₂]
          rw [List.getElem_append_left (by simp [sIdx₂, B₂', hB₂_len] <;> omega), List.getElem_take, List.getElem_drop]
        have heq_b : B₁'[sIdx₁ + j₁ + 1]'(by simp [sIdx₁, B₁', hB₁_len] <;> omega) =
            B₂'[sIdx₂ + j₁]'(by simp [sIdx₂, B₂', hB₂_len] <;> omega) := by
          rw [← h1, ← h2]; simp [hmoved_eq]
        have hne_b : B₁'[sIdx₁ + j₁ + 1]'(by simp [sIdx₁, B₁', hB₁_len] <;> omega) ≠ [] := by
          have := (h₁.1.2.2.1 (0, B₁) (by simp) (B₁[sIdx₁ + j₁ + 1]'(by simp [sIdx₁, B₁', hB₁_len] <;> omega)) (List.getElem_mem _)).1
          simp [B₁', this]
        obtain ⟨my, hmy₁⟩ : ∃ my, (B₁'[sIdx₁ + j₁ + 1]'(by simp [sIdx₁, B₁', hB₁_len] <;> omega)).getLast? = some my :=
          Option.ne_none_iff_exists'.1 (by rw [ne_eq, List.getLast?_eq_none_iff]; exact hne_b)
        have hmy₂ : (B₂'[sIdx₂ + j₁]'(by simp [sIdx₂, B₂', hB₂_len] <;> omega)).getLast? = some my := by rwa [← heq_b]
        have hlt1 := hdom₁' (sIdx₁ + j₁) (sIdx₁ + j₁ + 1) hsj₁ (by simp [sIdx₁, B₁', hB₁_len] <;> omega) (by omega) mx my hmx₁ hmy₁
        have hlt2 := hdom₂' (sIdx₂ + j₁) (sIdx₂ + j₂) (by simp [sIdx₂, B₂', hB₂_len] <;> omega) hsj₂ (by omega) my mx hmy₂ hmx₂
        omega
      · have hlen₁ : moved₁.length = k := by simp [moved₁, sIdx₁, B₁', hB₁_len]; omega
        have hlen₂ : moved₂.length = k := by simp [moved₂, sIdx₂, B₂', hB₂_len]; omega
        have hj₂_lt_k : j₂ < k := by omega
        have h1 : moved₁[j₂]'(by omega) = B₁'[sIdx₁ + j₂]'(by simp [sIdx₁, B₁', hB₁_len] <;> omega) := by
          simp only [moved₁]
          rw [List.getElem_append_left (by simp [sIdx₁, B₁', hB₁_len] <;> omega), List.getElem_take, List.getElem_drop]
        have h2 : moved₂[j₂]'(by omega) = B₂'[sIdx₂ + j₂ + 1]'(by simp [sIdx₂, B₂', hB₂_len] <;> omega) := by
          simp only [moved₂]
          rw [List.getElem_append_right (by simp [sIdx₂, B₂', hB₂_len] <;> omega), List.getElem_drop]
          have hlen_t : ((B₂'.drop sIdx₂).take j₂).length = j₂ := by simp [sIdx₂, B₂', hB₂_len] <;> omega
          simp only [hlen_t, Nat.sub_self, Nat.add_zero]
        have heq_b : B₁'[sIdx₁ + j₂]'(by simp [sIdx₁, B₁', hB₁_len] <;> omega) =
            B₂'[sIdx₂ + j₂ + 1]'(by simp [sIdx₂, B₂', hB₂_len] <;> omega) := by
          rw [← h1, ← h2]; simp [hmoved_eq]
        have hne_b : B₁'[sIdx₁ + j₂]'(by simp [sIdx₁, B₁', hB₁_len] <;> omega) ≠ [] := by
          have := (h₁.1.2.2.1 (0, B₁) (by simp) (B₁[sIdx₁ + j₂]'(by simp [sIdx₁, B₁', hB₁_len] <;> omega)) (List.getElem_mem _)).1
          simp [B₁', this]
        obtain ⟨my, hmy₁⟩ : ∃ my, (B₁'[sIdx₁ + j₂]'(by simp [sIdx₁, B₁', hB₁_len] <;> omega)).getLast? = some my :=
          Option.ne_none_iff_exists'.1 (by rw [ne_eq, List.getLast?_eq_none_iff]; exact hne_b)
        have hmy₂ : (B₂'[sIdx₂ + j₂ + 1]'(by simp [sIdx₂, B₂', hB₂_len] <;> omega)).getLast? = some my := by rwa [← heq_b]
        have hlt1 := hdom₁' (sIdx₁ + j₂) (sIdx₁ + j₁) (by simp [sIdx₁, B₁', hB₁_len] <;> omega) hsj₁ (by omega) my mx hmy₁ hmx₁
        have hlt2 := hdom₂' (sIdx₂ + j₂) (sIdx₂ + j₂ + 1) hsj₂ (by simp [sIdx₂, B₂', hB₂_len] <;> omega) (by omega) mx my hmx₂ hmy₂
        omega
    subst hj_eq
    have htake_eq : B₁'.take sIdx₁ = B₂'.take sIdx₂ := by
      have := List.append_inj_left' hkept_eq rfl
      exact this
    have hmtake_eq : (B₁'.drop sIdx₁).take j₁ = (B₂'.drop sIdx₂).take j₁ := by
      have hlen_t1 : ((B₁'.drop sIdx₁).take j₁).length = j₁ := by simp [sIdx₁, B₁', hB₁_len] <;> omega
      have hlen_t2 : ((B₂'.drop sIdx₂).take j₁).length = j₁ := by simp [sIdx₂, B₂', hB₂_len] <;> omega
      exact List.append_inj_left hmoved_eq (by omega)
    have hmdrop_eq : B₁'.drop (sIdx₁ + j₁ + 1) = B₂'.drop (sIdx₂ + j₁ + 1) := by
      have hlen_t1 : ((B₁'.drop sIdx₁).take j₁).length = j₁ := by simp [sIdx₁, B₁', hB₁_len] <;> omega
      have hlen_t2 : ((B₂'.drop sIdx₂).take j₁).length = j₁ := by simp [sIdx₂, B₂', hB₂_len] <;> omega
      exact List.append_inj_right hmoved_eq (by omega)
    have hB₁'_split : B₁' = B₁'.take sIdx₁ ++ (B₁'.drop sIdx₁).take j₁ ++ [B₁'[sIdx₁ + j₁]'hsj₁] ++ B₁'.drop (sIdx₁ + j₁ + 1) := by
      calc B₁' = B₁'.take sIdx₁ ++ B₁'.drop sIdx₁ := (List.take_append_drop sIdx₁ B₁').symm
        _ = B₁'.take sIdx₁ ++ ((B₁'.drop sIdx₁).take j₁ ++ (B₁'.drop sIdx₁).drop j₁) := by rw [List.take_append_drop j₁ (B₁'.drop sIdx₁)]
        _ = B₁'.take sIdx₁ ++ ((B₁'.drop sIdx₁).take j₁ ++ B₁'.drop (sIdx₁ + j₁)) := by rw [List.drop_drop]
        _ = B₁'.take sIdx₁ ++ ((B₁'.drop sIdx₁).take j₁ ++ (B₁'[sIdx₁ + j₁]'hsj₁ :: B₁'.drop (sIdx₁ + j₁ + 1))) := by
              rw [List.drop_eq_getElem_cons hsj₁]
        _ = B₁'.take sIdx₁ ++ (B₁'.drop sIdx₁).take j₁ ++ [B₁'[sIdx₁ + j₁]'hsj₁] ++ B₁'.drop (sIdx₁ + j₁ + 1) := by
              simp [List.append_assoc]
    have hB₂'_split : B₂' = B₂'.take sIdx₂ ++ (B₂'.drop sIdx₂).take j₁ ++ [B₂'[sIdx₂ + j₁]'hsj₂] ++ B₂'.drop (sIdx₂ + j₁ + 1) := by
      calc B₂' = B₂'.take sIdx₂ ++ B₂'.drop sIdx₂ := (List.take_append_drop sIdx₂ B₂').symm
        _ = B₂'.take sIdx₂ ++ ((B₂'.drop sIdx₂).take j₁ ++ (B₂'.drop sIdx₂).drop j₁) := by rw [List.take_append_drop j₁ (B₂'.drop sIdx₂)]
        _ = B₂'.take sIdx₂ ++ ((B₂'.drop sIdx₂).take j₁ ++ B₂'.drop (sIdx₂ + j₁)) := by rw [List.drop_drop]
        _ = B₂'.take sIdx₂ ++ ((B₂'.drop sIdx₂).take j₁ ++ (B₂'[sIdx₂ + j₁]'hsj₂ :: B₂'.drop (sIdx₂ + j₁ + 1))) := by
              rw [List.drop_eq_getElem_cons hsj₂]
        _ = B₂'.take sIdx₂ ++ (B₂'.drop sIdx₂).take j₁ ++ [B₂'[sIdx₂ + j₁]'hsj₂] ++ B₂'.drop (sIdx₂ + j₁ + 1) := by
              simp [List.append_assoc]
    have hB'_eq : B₁' = B₂' := by rw [hB₁'_split, hB₂'_split, htake_eq, hmtake_eq, hbstar_eq, hmdrop_eq]
    exact ⟨rfl, rfl, by rw [hsegPref, map_map_add_one_inj hB'_eq]⟩


-- Disjointness among the 4 expansion families
-- Helper: in expIV ss (for n >= 1), 1 is in B and [1] is the last block of the (0, B) segment
-- In expIII p ss, 1 is in B at a block of length >= 2
-- In expI ss, the second-to-last segment is (1, [])
-- In expII k j ss, the second-to-last segment is (1, kept) with kept != []
lemma segs_getLast2_ne_one_of_shift {prefInit : Segs} {B : List (List ℕ)}
    (hpos : ∀ s ∈ prefInit, 1 ≤ s.1) :
    ∀ pref K B₂, shiftSegs prefInit ++ [(0, B)] ≠ pref ++ [(1, K), (0, B₂)] := by
  intro pref K B₂ heq
  have h1 : shiftSegs prefInit ++ [(0, B)] = (pref ++ [(1, K)]) ++ [(0, B₂)] := by
    simpa [List.append_assoc] using heq
  have hpref : shiftSegs prefInit = pref ++ [(1, K)] := List.append_inj_left' h1 rfl
  have hmem : (1, K) ∈ shiftSegs prefInit := by rw [hpref]; simp
  simp only [shiftSegs, List.mem_map] at hmem
  obtain ⟨s, hs, hse⟩ := hmem
  have := hpos s hs
  have hfst := congrArg Prod.fst hse
  simp [shiftSeg] at hfst; omega

lemma expIV_ne_expI {n k : ℕ} {ss₁ ss₂ : Segs}
    (h₁ : ss₁ ∈ SegsSet (n + 1) k) (h₂ : ss₂ ∈ SegsSet (n + 1) (k + 1)) :
    expIV ss₁ ≠ expI ss₂ := by
  obtain ⟨segPref₁, B₁, rfl⟩ := validSegs_last_zero h₁.1
  obtain ⟨segPref₂, B₂, rfl⟩ := validSegs_last_zero h₂.1
  simp only [expIV, expI, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]
  exact segs_getLast2_ne_one_of_shift (validSegs_init_pos h₁.1).1 _ _ _

lemma expIV_ne_expII {n k m j : ℕ} {ss₁ ss₂ : Segs}
    (h₁ : ss₁ ∈ SegsSet (n + 1) k) (h₂ : ss₂ ∈ SegsSet (n + 1) m) :
    expIV ss₁ ≠ expII k j ss₂ := by
  obtain ⟨segPref₁, B₁, rfl⟩ := validSegs_last_zero h₁.1
  obtain ⟨segPref₂, B₂, rfl⟩ := validSegs_last_zero h₂.1
  rw [expII_append]
  simp only [expIV, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]
  exact segs_getLast2_ne_one_of_shift (validSegs_init_pos h₁.1).1 _ _ _

lemma expIII_ne_expI {n k p : ℕ} {ss₁ ss₂ : Segs}
    (h₁ : ss₁ ∈ SegsSet (n + 1) (k + 1)) (h₂ : ss₂ ∈ SegsSet (n + 1) (k + 1)) :
    expIII p ss₁ ≠ expI ss₂ := by
  obtain ⟨segPref₁, B₁, rfl⟩ := validSegs_last_zero h₁.1
  obtain ⟨segPref₂, B₂, rfl⟩ := validSegs_last_zero h₂.1
  rw [expIII_append]
  simp only [expI, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]
  exact segs_getLast2_ne_one_of_shift (validSegs_init_pos h₁.1).1 _ _ _

lemma expIII_ne_expII {n k p m j : ℕ} {ss₁ ss₂ : Segs}
    (h₁ : ss₁ ∈ SegsSet (n + 1) (k + 1)) (h₂ : ss₂ ∈ SegsSet (n + 1) m) :
    expIII p ss₁ ≠ expII k j ss₂ := by
  obtain ⟨segPref₁, B₁, rfl⟩ := validSegs_last_zero h₁.1
  obtain ⟨segPref₂, B₂, rfl⟩ := validSegs_last_zero h₂.1
  rw [expIII_append, expII_append]
  exact segs_getLast2_ne_one_of_shift (validSegs_init_pos h₁.1).1 _ _ _

lemma expIV_ne_expIII {n k p : ℕ} {ss₁ ss₂ : Segs} (hp : p < k)
    (h₁ : ss₁ ∈ SegsSet (n + 1) k) (h₂ : ss₂ ∈ SegsSet (n + 1) (k + 1)) :
    expIV ss₁ ≠ expIII p ss₂ := by
  obtain ⟨segPref₁, B₁, rfl⟩ := validSegs_last_zero h₁.1
  obtain ⟨segPref₂, B₂, rfl⟩ := validSegs_last_zero h₂.1
  have hB₂_len : B₂.length = k := by
    have hl := h₂.2
    simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton] at hl; omega
  rw [expIII_append]
  simp only [expIV, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]
  intro heq
  have hlast := List.append_inj_right' heq rfl
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hlast
  -- [1] is in LHS, so [1] is in RHS; but every block in RHS has either length >= 2 or elements >= 2!
  have hmem1 : [1] ∈ B₁.map (List.map (· + 1)) ++ [[1]] := by simp
  rw [hlast] at hmem1
  set B₂' := B₂.map (List.map (· + 1))
  have hp' : p < B₂'.length := by simp [B₂', hB₂_len, hp]
  have hgetD : B₂'.getD p [] = B₂'[p]'hp' := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp', Option.getD_some]
  simp only [List.mem_append, List.mem_singleton] at hmem1
  have hnot_in_B₂' : [1] ∉ B₂' := by
    intro hmem
    simp only [B₂', List.mem_map] at hmem
    obtain ⟨b₀, hb₀, hbe⟩ := hmem
    have h1mem : 1 ∈ b₀.map (· + 1) := by rw [hbe]; simp
    rw [List.mem_map] at h1mem
    obtain ⟨x₀, hx₀, hx1⟩ := h1mem
    have := (validSegs_init_pos h₂.1).2.2 b₀ hb₀ x₀ hx₀; omega
  rcases hmem1 with (hm | hm) | hm
  · exact hnot_in_B₂' (List.mem_of_mem_take hm)
  · rw [hgetD] at hm
    have hne : B₂'[p]'hp' ≠ [] := by
      have := (h₂.1.2.2.1 (0, B₂) (by simp) (B₂[p]'(by omega)) (List.getElem_mem _)).1
      simp [B₂', this]
    have := congrArg List.tail hm
    simp at this; exact hne this
  · exact hnot_in_B₂' (List.mem_of_mem_drop hm)

lemma expI_ne_expII {n k m j : ℕ} {ss₁ ss₂ : Segs}
    (h₁ : ss₁ ∈ SegsSet (n + 1) (k + 1)) (h₂ : ss₂ ∈ SegsSet (n + 1) m) :
    expI ss₁ ≠ expII k j ss₂ := by
  obtain ⟨segPref₁, B₁, rfl⟩ := validSegs_last_zero h₁.1
  obtain ⟨segPref₂, B₂, rfl⟩ := validSegs_last_zero h₂.1
  rw [expII_append]
  simp only [expI, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]
  intro heq
  have htail := List.append_inj_right' heq rfl
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at htail
  have hlen := congrArg List.length htail.1
  simp at hlen

-- Helper: unshiftSegs preserves segsDom when all elements of flattenSegs ss are >= 1
lemma segsDom_unshiftSegs {ss : Segs} (h : segsDom ss) (hpos : ∀ x ∈ flattenSegs ss, 1 ≤ x) :
    segsDom (unshiftSegs ss) := by
  induction ss with
  | nil => trivial
  | cons s rest ih =>
    simp only [unshiftSegs, List.map_cons, segsDom]
    refine ⟨?_, ih h.2 (fun x hx => hpos x (by simp only [flattenSegs, List.flatMap_cons, List.mem_append]; exact Or.inr hx))⟩
    intro j hj mx hmx
    simp only [unshiftSeg, List.length_map] at hj
    simp only [unshiftSeg, List.getElem_map] at hmx
    cases hlast : s.2[j].getLast? with
    | none => simp [List.getLast?_map, hlast] at hmx
    | some mx0 =>
      rw [List.getLast?_map, hlast] at hmx
      simp only [Option.map_some, Option.some.injEq] at hmx
      have hdom := h.1 j hj mx0 hlast
      have hmx0_pos : 1 ≤ mx0 := hpos mx0 (by
        simp only [flattenSegs, List.flatMap_cons, List.mem_append, flattenSeg, List.mem_cons, List.mem_flatten]
        exact Or.inl (Or.inr ⟨s.2[j], List.getElem_mem _, List.mem_of_getLast? hlast⟩))
      constructor
      · intro b₂ hb₂ x hx
        simp only [unshiftSeg, ← List.map_drop, List.mem_map] at hb₂
        obtain ⟨b₀, hb₀, rfl⟩ := hb₂
        rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
        have := hdom.1 b₀ hb₀ x₀ hx₀
        have hx0_pos : 1 ≤ x₀ := hpos x₀ (by
          simp only [flattenSegs, List.flatMap_cons, List.mem_append, flattenSeg, List.mem_cons, List.mem_flatten]
          exact Or.inl (Or.inr ⟨b₀, List.mem_of_mem_drop hb₀, hx₀⟩))
        omega
      · intro x hx
        change x ∈ flattenSegs (unshiftSegs rest) at hx
        rw [flattenSegs_unshiftSegs, List.mem_map] at hx
        obtain ⟨x₀, hx₀, rfl⟩ := hx
        have := hdom.2 x₀ hx₀
        have hx0_pos : 1 ≤ x₀ := hpos x₀ (by simp only [flattenSegs, List.flatMap_cons, List.mem_append]; exact Or.inr hx₀)
        omega

-- Helper: in a strictly increasing list, every element is <= its last element
lemma le_of_mem_getLast? {b : List ℕ} (hpw : b.Pairwise (· < ·)) {mx : ℕ}
    (hlast : b.getLast? = some mx) : ∀ x ∈ b, x ≤ mx := by
  induction b with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp at hlast; subst hlast
      intro x hx; simp at hx; omega
    | cons c rest' =>
      rw [List.getLast?_cons_cons] at hlast
      rw [List.pairwise_cons] at hpw
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · have hmx_mem : mx ∈ c :: rest' := List.mem_of_getLast? hlast
        exact le_of_lt (hpw.1 mx hmx_mem)
      · exact ih hpw.2 hlast x hx'

-- Helper: SegsSet 1 1 = {[(0, [])]}
lemma SegsSet_one_one : SegsSet 1 1 = {[(0, [])]} := by
  ext ss
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨segPref, B, rfl⟩ := validSegs_last_zero h.1
    have hBlen : B.length = 0 := by
      have hl := h.2
      simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hl; omega
    have hBnil : B = [] := List.eq_nil_of_length_eq_zero hBlen
    subst hBnil
    have hlen : (flattenSegs (segPref ++ [(0, [])])).length = 1 := by simpa using h.1.1.length_eq
    simp only [flattenSegs_append, flattenSegs, List.flatMap_singleton, flattenSeg,
      List.flatten_nil, List.length_append, List.length_singleton] at hlen
    have hinit_nil : segPref = [] := by
      cases segPref with
      | nil => rfl
      | cons s rest => simp [flattenSeg] at hlen
    subst hinit_nil; rfl
  · rintro rfl
    have h0 : ([] : Segs) ∈ SegsSet 0 0 := by rw [SegsSet_zero_zero]; rfl
    simpa [expIV] using expIV_mem h0

lemma SegsSet_one_ge_two (k : ℕ) : SegsSet 1 (k + 2) = ∅ := by
  ext ss
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have := SegsSet_label_le h.1
  rw [h.2] at this; omega


lemma map_sub_one_add_one {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) :
    (l.map (· - 1)).map (· + 1) = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by have := h a List.mem_cons_self; omega, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

lemma map_blocks_sub_add {B : List (List ℕ)} (h : ∀ b ∈ B, ∀ x ∈ b, 1 ≤ x) :
    (B.map (List.map (· - 1))).map (List.map (· + 1)) = B := by
  induction B with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨map_sub_one_add_one (h b List.mem_cons_self),
      ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))⟩

lemma pairwise_sub_one_lt {b : List ℕ} (hpw : b.Pairwise (· < ·)) (hpos : ∀ x ∈ b, 1 ≤ x) :
    (b.map (· - 1)).Pairwise (· < ·) := by
  induction b with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hpw ⊢
    refine ⟨fun y hy => ?_, ih hpw.2 (fun x hx => hpos x (List.mem_cons_of_mem _ hx))⟩
    rw [List.mem_map] at hy; obtain ⟨y₀, hy₀, rfl⟩ := hy
    have ha := hpos a List.mem_cons_self
    have hy' := hpos y₀ (List.mem_cons_of_mem _ hy₀)
    have hlt := hpw.1 y₀ hy₀
    omega

lemma pairwise_unshiftSegs {pref : Segs} (hpw : (pref.map Prod.fst).Pairwise (· > ·))
    (hpos : ∀ s ∈ pref, 1 ≤ s.1) : ((unshiftSegs pref).map Prod.fst).Pairwise (· > ·) := by
  induction pref with
  | nil => exact List.Pairwise.nil
  | cons s rest ih =>
    simp only [unshiftSegs, List.map_cons, List.pairwise_cons, unshiftSeg] at hpw ⊢
    refine ⟨fun y hy => ?_, ih hpw.2 (fun s' hs' => hpos s' (List.mem_cons_of_mem _ hs'))⟩
    simp only [List.mem_map] at hy
    obtain ⟨s', hs', rfl⟩ := hy
    obtain ⟨s₀, hs₀, rfl⟩ := hs'
    have hs1 := hpos s List.mem_cons_self
    have hs₀1 := hpos s₀ (List.mem_cons_of_mem _ hs₀)
    have hgt := hpw.1 s₀.1 (List.mem_map.2 ⟨s₀, hs₀, rfl⟩)
    simp only [unshiftSeg]; omega

lemma blocksValid_unshiftSegs {pref : Segs} (hbv : ∀ s ∈ pref, blocksValid s.1 s.2)
    (hpos : ∀ s ∈ pref, 1 ≤ s.1) : ∀ s ∈ unshiftSegs pref, blocksValid s.1 s.2 := by
  intro s hs
  simp only [unshiftSegs, List.mem_map] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := hs
  intro b hb
  simp only [unshiftSeg, List.mem_map] at hb
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  have h0 := hbv s₀ hs₀ b₀ hb₀
  have hs₀_pos := hpos s₀ hs₀
  refine ⟨by simp [h0.1], pairwise_sub_one_lt h0.2.1 (fun x hx => by have := h0.2.2 x hx; omega), ?_⟩
  intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
  have := h0.2.2 x₀ hx₀; simp only [unshiftSeg]; omega

lemma blocksValid_unshift {B : List (List ℕ)}
    (hbv : ∀ b ∈ B, b ≠ [] ∧ b.Pairwise (· < ·) ∧ ∀ x ∈ b, 2 ≤ x) :
    blocksValid 0 (B.map (List.map (· - 1))) := by
  intro b hb
  rw [List.mem_map] at hb; obtain ⟨b₀, hb₀, rfl⟩ := hb
  have h0 := hbv b₀ hb₀
  refine ⟨by simp [h0.1], pairwise_sub_one_lt h0.2.1 (fun x hx => by have := h0.2.2 x hx; omega), ?_⟩
  intro x hx; rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
  have := h0.2.2 x₀ hx₀; omega

lemma takeWhile_props {α : Type*} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length ∧
    (∀ i (hi : i < (l.takeWhile p).length) (hil : i < l.length), p (l[i]'hil) = true) ∧
    (∀ (h : (l.takeWhile p).length < l.length), p (l[(l.takeWhile p).length]'h) = false) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hpa : p a with
    | false =>
      simp only [List.takeWhile_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      exact ⟨Nat.zero_le _, fun i hi _ => by omega, fun _ => by simpa using hpa⟩
    | true =>
      simp only [List.takeWhile_cons, hpa, ↓reduceIte, List.length_cons]
      refine ⟨Nat.succ_le_succ ih.1, ?_, ?_⟩
      · intro i hi hil
        cases i with
        | zero => simpa using hpa
        | succ i' => exact ih.2.1 i' (by omega) (by omega)
      · intro hlt
        exact ih.2.2 (by omega)

lemma SegsSet_succ_decomp (n k : ℕ) :
    SegsSet (n + 2) (k + 1) =
      (expIV '' SegsSet (n + 1) k) ∪
      (expI '' SegsSet (n + 1) (k + 1)) ∪
      (⋃ p ∈ Finset.range k, expIII p '' SegsSet (n + 1) (k + 1)) ∪
      (⋃ m ∈ Finset.Icc (k + 2) (n + 1), ⋃ j ∈ Finset.range (k + 1), expII k j '' SegsSet (n + 1) m) := by
  ext ss
  constructor
  · intro h
    obtain ⟨segPref, B, rfl⟩ := validSegs_last_zero h.1
    have hBlen : B.length = k := by
      have hl := h.2
      simp only [segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hl; omega
    have hnd : (flattenSegs (segPref ++ [(0, B)])).Nodup := h.1.1.nodup_iff.2 List.nodup_range
    have h1mem : 1 ∈ flattenSegs (segPref ++ [(0, B)]) := by rw [h.1.1.mem_iff]; simp
    obtain ⟨hinit_pos, hinit_fl_pos, hB_pos⟩ := validSegs_init_pos h.1
    have hdom_all := (segsDom_append_iff segPref [(0, B)]).1 h.1.2.2.2
    rw [flattenSegs_append, List.mem_append] at h1mem
    rcases h1mem with h1_init | h1_last
    · have hinit_ne : segPref ≠ [] := by intro hnil; subst hnil; simp [flattenSegs] at h1_init
      have hinit_split := List.dropLast_append_getLast hinit_ne
      set pref := segPref.dropLast
      set sLast := segPref.getLast hinit_ne
      have hsLast_fst : sLast.1 = 1 := by
        rw [← hinit_split, flattenSegs_append, List.mem_append] at h1_init
        rcases h1_init with h1_pref | h1_sl
        · exfalso
          rw [flattenSegs, List.mem_flatMap] at h1_pref
          obtain ⟨s, hs, h1s⟩ := h1_pref
          have hge := flattenSeg_ge s (h.1.2.2.1 s (by rw [← hinit_split]; exact List.mem_append_left _ (List.mem_append_left _ hs))) 1 h1s
          have hpw := h.1.2.1
          rw [← hinit_split, List.append_assoc, List.map_append, List.pairwise_append] at hpw
          have hgt : s.1 > sLast.1 := hpw.2.2 s.1 (List.mem_map.2 ⟨s, hs, rfl⟩) sLast.1 (by simp)
          have hsl_pos := hinit_pos sLast (List.getLast_mem hinit_ne)
          omega
        · simp only [flattenSegs, List.flatMap_singleton] at h1_sl
          have hge := flattenSeg_ge sLast (h.1.2.2.1 sLast (List.mem_append_left _ (List.getLast_mem hinit_ne))) 1 h1_sl
          have hsl_pos := hinit_pos sLast (List.getLast_mem hinit_ne)
          omega
      set K := sLast.2
      have hss_eq : segPref ++ [(0, B)] = pref ++ [(1, K), (0, B)] := by
        have hsLast_eq : sLast = (1, K) := Prod.ext hsLast_fst rfl
        rw [← hinit_split, hsLast_eq, List.append_assoc]; rfl
      have hpref_pos : ∀ s ∈ pref, 2 ≤ s.1 := by
        intro s hs
        have hpw := h.1.2.1
        rw [hss_eq, List.map_append, List.pairwise_append] at hpw
        have hgt : s.1 > 1 := hpw.2.2 s.1 (List.mem_map.2 ⟨s, hs, rfl⟩) 1 (by simp)
        omega
      have hpref_fl_pos : ∀ x ∈ flattenSegs pref, 2 ≤ x := by
        intro x hx
        rw [flattenSegs, List.mem_flatMap] at hx
        obtain ⟨s, hs, hxs⟩ := hx
        have hge := flattenSeg_ge s (h.1.2.2.1 s (by rw [hss_eq]; exact List.mem_append_left _ hs)) x hxs
        have := hpref_pos s hs; omega
      have hK_pos : ∀ b ∈ K, ∀ x ∈ b, 2 ≤ x := by
        intro b hb x hx
        have hbv := h.1.2.2.1 (1, K) (by rw [hss_eq]; simp) b hb
        have := hbv.2.2 x hx; omega
      have hB_ge2 : ∀ b ∈ B, ∀ x ∈ b, 2 ≤ x := by
        intro b hb x hx
        have hx1 := hB_pos b hb x hx
        have hne1 : x ≠ 1 := by
          intro hxeq; subst hxeq
          rw [hss_eq, flattenSegs_append] at hnd
          have hnd_r := (List.nodup_append.1 hnd).2.1
          simp only [flattenSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, flattenSeg] at hnd_r
          have hnd_1 := List.nodup_cons.1 hnd_r
          exact hnd_1.1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨b, hb, hx⟩)))
        omega
      have hdom_pref_KB : segsDom (pref ++ [(1, K), (0, B)]) := by rw [← hss_eq]; exact h.1.2.2.2
      have hdom_pkb := (segsDom_append_iff pref [(1, K), (0, B)]).1 hdom_pref_KB
      have hpw_pref : (pref.map Prod.fst).Pairwise (· > ·) := by
        have hpw := h.1.2.1
        rw [hss_eq, List.map_append, List.pairwise_append] at hpw
        exact hpw.1
      have hbv_pref : ∀ s ∈ pref, blocksValid s.1 s.2 :=
        fun s hs => h.1.2.2.1 s (by rw [hss_eq]; exact List.mem_append_left _ hs)
      cases hK : K with
      | nil =>
        left; left; right
        set B₀ := B.map (List.map (· - 1))
        set ss₀ := unshiftSegs pref ++ [(0, B₀)]
        refine ⟨ss₀, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
        · have hperm_ss : (flattenSegs (pref ++ [(1, []), (0, B)])).Perm (List.range (n + 2)) := by
            have := h.1.1; rwa [hss_eq, hK] at this
          have hfl_ss₀ : (flattenSegs ss₀).map (· + 1) = flattenSegs pref ++ (1 :: B.flatten) := by
            rw [flattenSegs_append, List.map_append, flattenSegs_unshiftSegs]
            simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.map_cons, B₀]
            congr 1
            · exact map_sub_one_add_one (fun x hx => by have := hpref_fl_pos x hx; omega)
            · congr 1
              rw [← List.map_flatten]
              exact map_sub_one_add_one (fun x hx => by
                rw [List.mem_flatten] at hx; obtain ⟨b, hb, hxb⟩ := hx
                have := hB_ge2 b hb x hxb; omega)
          have hrel : (flattenSegs (pref ++ [(1, []), (0, B)])).Perm (0 :: (flattenSegs ss₀).map (· + 1)) := by
            rw [hfl_ss₀, flattenSegs_append]
            simp only [flattenSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, flattenSeg, List.flatten_nil]
            have hsw : (1 :: 0 :: B.flatten).Perm (0 :: 1 :: B.flatten) := List.Perm.swap 0 1 _
            exact (hsw.append_left _).trans List.perm_middle
          rw [range_succ_eq_cons_mapB (n + 1)] at hperm_ss
          exact perm_of_map_add_one ((hrel.symm.trans hperm_ss).cons_inv)
        · rw [List.map_append, List.pairwise_append]
          refine ⟨pairwise_unshiftSegs hpw_pref (fun s hs => by have := hpref_pos s hs; omega), by simp, ?_⟩
          intro a ha b hb
          simp only [unshiftSegs, List.map_map, Function.comp_def, unshiftSeg, List.mem_map] at ha
          obtain ⟨s, hs, rfl⟩ := ha; have := hpref_pos s hs; simp at hb; subst hb; omega
        · intro s hs
          rw [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · exact blocksValid_unshiftSegs hbv_pref (fun s' hs' => by have := hpref_pos s' hs'; omega) s hs
          · exact blocksValid_unshift (fun b hb => ⟨(h.1.2.2.1 (0, B) (by simp) b hb).1,
              (h.1.2.2.1 (0, B) (by simp) b hb).2.1, hB_ge2 b hb⟩)
        · rw [segsDom_append_iff]
          refine ⟨segsDom_unshiftSegs hdom_pkb.1 (fun x hx => by have := hpref_fl_pos x hx; omega), ?_, ?_⟩
          · rw [segsDom_singleton]
            intro r hr mx hmx b₂ hb₂ x hx
            simp only [B₀, List.length_map] at hr
            simp only [B₀, List.getElem_map] at hmx
            cases hlast : B[r].getLast? with
            | none => simp [List.getLast?_map, hlast] at hmx
            | some mx0 =>
              rw [List.getLast?_map, hlast] at hmx; simp at hmx
              simp only [B₀, ← List.map_drop, List.mem_map] at hb₂
              obtain ⟨b₀, hb₀, rfl⟩ := hb₂
              rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
              have hdomB := (segsDom_singleton 0 B).1 hdom_pkb.2.1.2
              have := hdomB r hr mx0 hlast b₀ hb₀ x₀ hx₀
              have hmx0_pos := hB_ge2 B[r] (List.getElem_mem _) mx0 (List.mem_of_getLast? hlast)
              have hx0_pos := hB_ge2 b₀ (List.mem_of_mem_drop hb₀) x₀ hx₀
              omega
          · intro s hs r hr mx hmx x hx
            simp only [unshiftSegs, List.mem_map] at hs; obtain ⟨s₀, hs₀, rfl⟩ := hs
            simp only [unshiftSeg, List.length_map] at hr
            simp only [unshiftSeg, List.getElem_map] at hmx
            cases hlast : s₀.2[r].getLast? with
            | none => simp [List.getLast?_map, hlast] at hmx
            | some mx0 =>
              rw [List.getLast?_map, hlast] at hmx; simp at hmx
              have hmx0_pos : 2 ≤ mx0 := hpref_fl_pos mx0 (by
                rw [flattenSegs, List.mem_flatMap]
                exact ⟨s₀, hs₀, by simp [flattenSeg, List.mem_flatten]; exact Or.inr ⟨s₀.2[r], List.getElem_mem _, List.mem_of_getLast? hlast⟩⟩)
              simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.mem_cons] at hx
              rcases hx with rfl | hx
              · omega
              · rw [List.mem_flatten] at hx; obtain ⟨b', hb', hxb'⟩ := hx
                simp only [B₀, List.mem_map] at hb'; obtain ⟨b₀, hb₀, rfl⟩ := hb'
                rw [List.mem_map] at hxb'; obtain ⟨x₀, hx₀, rfl⟩ := hxb'
                have hx0_mem : x₀ ∈ flattenSegs [(1, K), (0, B)] := by
                  simp only [flattenSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    flattenSeg, List.mem_append, List.mem_cons, List.mem_flatten]
                  exact Or.inr (Or.inr ⟨b₀, hb₀, hx₀⟩)
                have := hdom_pkb.2.2 s₀ hs₀ r hr mx0 hlast x₀ hx0_mem
                have hx0_pos := hB_ge2 b₀ hb₀ x₀ hx₀
                omega
        · simp [ss₀, segsLabel, B₀, hBlen]
        · rw [hss_eq, hK]
          simp only [ss₀, expI, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append, List.reverse_reverse]
          congr 1
          · exact shiftSegs_unshiftSegs pref (fun x hx => by have := hpref_fl_pos x hx; omega)
          · congr 2; congr 1
            exact map_blocks_sub_add (fun b hb x hx => by have := hB_ge2 b hb x hx; omega)
      | cons kHead kTail =>
        right
        have hK_ne : K ≠ [] := by rw [hK]; exact List.cons_ne_nil _ _
        have hK_len_pos : 1 ≤ K.length := by rw [hK]; simp
        have hK_split := List.dropLast_append_getLast hK_ne
        set Kinit := K.dropLast
        set bStar := K.getLast hK_ne
        have hbStar_mem : bStar ∈ K := List.getLast_mem hK_ne
        have hbStar_valid := h.1.2.2.1 (1, K) (by rw [hss_eq]; simp) bStar hbStar_mem
        obtain ⟨mxStar, hmxStar⟩ : ∃ mx, bStar.getLast? = some mx :=
          Option.ne_none_iff_exists'.1 (by rw [ne_eq, List.getLast?_eq_none_iff]; exact hbStar_valid.1)
        let pred : List ℕ → Bool := fun b => match b.getLast? with | some mx => decide (mxStar < mx) | none => false
        have htw := takeWhile_props pred B
        set j := (B.takeWhile pred).length
        have hj_le : j ≤ k := by rw [← hBlen]; exact htw.1
        have hj_lt : j < k + 1 := by omega
        set B₁ := Kinit ++ B.take j ++ [bStar] ++ B.drop j
        set B₀ := B₁.map (List.map (· - 1))
        set m := K.length + k + 1
        have hm_ge : k + 2 ≤ m := by dsimp [m]; omega
        have hB₁_len : B₁.length = m - 1 := by
          simp only [B₁, Kinit, List.length_append, List.length_dropLast, List.length_take,
            List.length_singleton, List.length_drop, hBlen, m]; omega
        have hB_dom := (segsDom_singleton 0 B).1 hdom_pkb.2.1.2
        have hB_last_dec : ∀ a b (ha : a < B.length) (hb : b < B.length), a < b →
            ∀ mxa mxb, (B[a]'ha).getLast? = some mxa → (B[b]'hb).getLast? = some mxb → mxb < mxa := by
          intro a b ha hb hab mxa mxb hma hmb
          have hmem : B[b]'hb ∈ B.drop (a + 1) := by
            rw [List.mem_iff_getElem]
            exact ⟨b - (a + 1), by simp; omega, by simp; congr 1; omega⟩
          exact hB_dom a (by omega) mxa hma _ hmem mxb (List.mem_of_getLast? hmb)
        have hlt_j : ∀ i (hi : i < j), ∀ mx, (B[i]'(by omega)).getLast? = some mx → mxStar < mx := by
          intro i hi mx hmx
          have hp := htw.2.1 i hi (by omega)
          simp only [pred, hmx, decide_eq_true_eq] at hp
          exact hp
        have hge_j : ∀ i (hi : i < B.length), j ≤ i → ∀ mx, (B[i]'hi).getLast? = some mx → mx < mxStar := by
          intro i hi hji mx hmx
          have hj_lt_B : j < B.length := by omega
          have hpf := htw.2.2 hj_lt_B
          have hbj_ne : B[j]'hj_lt_B ≠ [] := (h.1.2.2.1 (0, B) (by simp) _ (List.getElem_mem _)).1
          obtain ⟨mxj, hmxj⟩ : ∃ mxj, (B[j]'hj_lt_B).getLast? = some mxj :=
            Option.ne_none_iff_exists'.1 (by rw [ne_eq, List.getLast?_eq_none_iff]; exact hbj_ne)
          simp only [pred, hmxj, decide_eq_false_iff_not] at hpf
          have hle_j : mxj ≤ mxStar := Nat.le_of_not_lt hpf
          have hmx_le_mxj : mx ≤ mxj := by
            rcases eq_or_lt_of_le hji with rfl | hlt
            · rw [hmxj] at hmx; exact le_of_eq (Option.some.inj hmx).symm
            · exact le_of_lt (hB_last_dec j i hj_lt_B hi hlt mxj mx hmxj hmx)
          have hne_star : mx ≠ mxStar := by
            intro hxeq; subst hxeq
            rw [hss_eq, flattenSegs_append] at hnd
            have hnd_r := (List.nodup_append.1 hnd).2.1
            simp only [flattenSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, flattenSeg] at hnd_r
            have hnd_12 := (List.nodup_append.1 (List.nodup_cons.1 hnd_r).2).2.2
            exact hnd_12 mx (List.mem_flatten.2 ⟨bStar, hbStar_mem, List.mem_of_getLast? hmxStar⟩)
              mx (List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨B[i]'hi, List.getElem_mem hi, List.mem_of_getLast? hmx⟩)) rfl
          omega
        set ss₀ := unshiftSegs pref ++ [(0, B₀)]
        have hB₁_ge2 : ∀ b ∈ B₁, ∀ x ∈ b, 2 ≤ x := by
          intro b hb x hx
          simp only [B₁, List.mem_append, List.mem_singleton] at hb
          rcases hb with ((hb | hb) | rfl) | hb
          · exact hK_pos b (List.mem_of_mem_dropLast hb) x hx
          · exact hB_ge2 b (List.mem_of_mem_take hb) x hx
          · exact hK_pos bStar hbStar_mem x hx
          · exact hB_ge2 b (List.mem_of_mem_drop hb) x hx
        have hB₁_valid : ∀ b ∈ B₁, b ≠ [] ∧ b.Pairwise (· < ·) ∧ ∀ x ∈ b, 2 ≤ x := by
          intro b hb
          refine ⟨?_, ?_, hB₁_ge2 b hb⟩
          · simp only [B₁, List.mem_append, List.mem_singleton] at hb
            rcases hb with ((hb | hb) | rfl) | hb
            · exact (h.1.2.2.1 (1, K) (by rw [hss_eq]; simp) b (List.mem_of_mem_dropLast hb)).1
            · exact (h.1.2.2.1 (0, B) (by simp) b (List.mem_of_mem_take hb)).1
            · exact hbStar_valid.1
            · exact (h.1.2.2.1 (0, B) (by simp) b (List.mem_of_mem_drop hb)).1
          · simp only [B₁, List.mem_append, List.mem_singleton] at hb
            rcases hb with ((hb | hb) | rfl) | hb
            · exact (h.1.2.2.1 (1, K) (by rw [hss_eq]; simp) b (List.mem_of_mem_dropLast hb)).2.1
            · exact (h.1.2.2.1 (0, B) (by simp) b (List.mem_of_mem_take hb)).2.1
            · exact hbStar_valid.2.1
            · exact (h.1.2.2.1 (0, B) (by simp) b (List.mem_of_mem_drop hb)).2.1
        have hB₁_perm : B₁.Perm (K ++ B) := by
          have hB_sp : B = B.take j ++ B.drop j := (List.take_append_drop j B).symm
          conv_rhs => rw [← hK_split, hB_sp]
          simp only [B₁, List.append_assoc]
          apply List.Perm.append_left
          have hsw : (B.take j ++ [bStar]).Perm ([bStar] ++ B.take j) := List.perm_append_comm
          simpa [List.append_assoc] using hsw.append_right (B.drop j)
        have hss₀_valid : ss₀ ∈ SegsSet (n + 1) m := by
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · have hperm_ss : (flattenSegs (pref ++ [(1, K), (0, B)])).Perm (List.range (n + 2)) := by
              rw [← hss_eq]; exact h.1.1
            have hfl_ss₀ : (flattenSegs ss₀).map (· + 1) = flattenSegs pref ++ (1 :: B₁.flatten) := by
              rw [flattenSegs_append, List.map_append, flattenSegs_unshiftSegs]
              simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.map_cons, B₀]
              congr 1
              · exact map_sub_one_add_one (fun x hx => by have := hpref_fl_pos x hx; omega)
              · congr 1
                rw [← List.map_flatten]
                exact map_sub_one_add_one (fun x hx => by
                  rw [List.mem_flatten] at hx; obtain ⟨b, hb, hxb⟩ := hx
                  have := hB₁_ge2 b hb x hxb; omega)
            have hrel : (flattenSegs (pref ++ [(1, K), (0, B)])).Perm (0 :: (flattenSegs ss₀).map (· + 1)) := by
              rw [hfl_ss₀, flattenSegs_append]
              simp only [flattenSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, flattenSeg]
              have h1 : (1 :: K.flatten ++ (0 :: B.flatten)).Perm (0 :: (1 :: K.flatten ++ B.flatten)) := List.perm_middle
              have h2 : (1 :: K.flatten ++ B.flatten).Perm (1 :: B₁.flatten) := by
                have hflp : (K ++ B).flatten.Perm B₁.flatten := perm_flatten_of_perm hB₁_perm.symm
                simpa [List.cons_append, List.flatten_append] using hflp.cons 1
              exact ((h1.trans (h2.cons 0)).append_left _).trans List.perm_middle
            rw [range_succ_eq_cons_mapB (n + 1)] at hperm_ss
            exact perm_of_map_add_one ((hrel.symm.trans hperm_ss).cons_inv)
          · rw [List.map_append, List.pairwise_append]
            refine ⟨pairwise_unshiftSegs hpw_pref (fun s hs => by have := hpref_pos s hs; omega), by simp, ?_⟩
            intro a ha b hb
            simp only [unshiftSegs, List.map_map, Function.comp_def, unshiftSeg, List.mem_map] at ha
            obtain ⟨s, hs, rfl⟩ := ha; have := hpref_pos s hs; simp at hb; subst hb; omega
          · intro s hs
            rw [List.mem_append, List.mem_singleton] at hs
            rcases hs with hs | rfl
            · exact blocksValid_unshiftSegs hbv_pref (fun s' hs' => by have := hpref_pos s' hs'; omega) s hs
            · exact blocksValid_unshift hB₁_valid
          · rw [segsDom_append_iff]
            refine ⟨segsDom_unshiftSegs hdom_pkb.1 (fun x hx => by have := hpref_fl_pos x hx; omega), ?_, ?_⟩
            · have hdom_B₁ : ∀ r (hr : r + 1 < B₁.length) mx, (B₁[r]'(by omega)).getLast? = some mx →
                  ∀ b₂ ∈ B₁.drop (r + 1), ∀ x ∈ b₂, x < mx := by
                intro r hr mx hmx b₂ hb₂ x hx
                rw [List.mem_iff_getElem] at hb₂
                obtain ⟨t, ht, rfl⟩ := hb₂
                rw [List.getElem_drop] at hx
                have hrt : r + 1 + t < B₁.length := by simp only [List.length_drop] at ht; omega
                set L := Kinit.length
                have hL_eq : L + 1 = K.length := by simp only [L, Kinit, List.length_dropLast]; omega
                have hB₁_sum : B₁.length = L + 1 + B.length := by simp only [hB₁_len, m, hBlen]; omega
                have hK_get : ∀ i (hi : i < L), B₁[i]'(by omega) = K[i]'(by omega) := by
                  intro i hi; simp only [B₁, List.append_assoc]
                  rw [List.getElem_append_left (by omega)]
                  simp only [Kinit, List.getElem_dropLast]
                have hB_get_lt : ∀ i (hi : i < j), B₁[L + i]'(by omega) = B[i]'(by omega) := by
                  intro i hi; simp only [B₁, List.append_assoc]
                  rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hBlen] <;> omega),
                      List.getElem_take]
                  have : L + i - L = i := by omega
                  congr 1
                have hStar_get : B₁[L + j]'(by omega) = bStar := by
                  simp only [B₁, List.append_assoc]
                  rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [hBlen] <;> omega),
                      List.getElem_append_left (by simp [hBlen] <;> omega)]
                  have hlt_tk : (B.take j).length = j := by simp [hBlen]; omega
                  simp only [Nat.add_sub_cancel_left, hlt_tk, Nat.sub_self, List.getElem_singleton]
                have hB_get_ge : ∀ i (hi : j ≤ i) (hiB : i < B.length), B₁[L + 1 + i]'(by omega) = B[i]'hiB := by
                  intro i hi hiB; simp only [B₁, List.append_assoc]
                  rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [hBlen] <;> omega),
                      List.getElem_append_right (by simp [hBlen] <;> omega), List.getElem_drop]
                  have hlt_tk : (B.take j).length = j := by simp [hBlen]; omega
                  have : j + (L + 1 + i - L - (B.take j).length - 1) = i := by rw [hlt_tk]; omega
                  congr 1
                by_cases hrL : r < L
                · have hK_lt : r + 1 < K.length := by omega
                  have hmxK : (K[r]'(by omega)).getLast? = some mx := by rwa [← hK_get r hrL]
                  have hdomK := hdom_pkb.2.1.1 r (by omega) mx hmxK
                  by_cases h1 : r + 1 + t < L
                  · have hxK : x ∈ K[r + 1 + t]'(by omega) := by rwa [← hK_get (r + 1 + t) h1]
                    have hmem : K[r + 1 + t]'(by omega) ∈ K.drop (r + 1) := by
                      rw [List.mem_iff_getElem]; exact ⟨t, by simp <;> omega, by simp⟩
                    exact hdomK.1 _ hmem x hxK
                  · by_cases h2 : r + 1 + t < L + j
                    · have hidx : r + 1 + t = L + (r + 1 + t - L) := by omega
                      have hxB : x ∈ B[r + 1 + t - L]'(by omega) := by
                        rw [← hB_get_lt (r + 1 + t - L) (by omega)]; convert hx using 2; omega
                      exact hdomK.2 x (by simp [flattenSegs, flattenSeg, List.mem_flatten]; exact Or.inr ⟨B[r + 1 + t - L]'(by omega), List.getElem_mem _, hxB⟩)
                    · by_cases h3 : r + 1 + t = L + j
                      · have hxS : x ∈ bStar := by
                          have heq : B₁[r + 1 + t]'hrt = B₁[L + j]'(by omega) := by congr 1
                          rwa [← hStar_get, ← heq]
                        have hmem : bStar ∈ K.drop (r + 1) := by
                          rw [List.mem_iff_getElem]
                          refine ⟨L - (r + 1), by simp <;> omega, ?_⟩
                          simp only [List.getElem_drop, bStar, List.getLast_eq_getElem]
                          congr 1; omega
                        exact hdomK.1 bStar hmem x hxS
                      · have hxB : x ∈ B[r + 1 + t - (L + 1)]'(by omega) := by
                          rw [← hB_get_ge (r + 1 + t - (L + 1)) (by omega) (by omega)]; convert hx using 2; omega
                        exact hdomK.2 x (by simp [flattenSegs, flattenSeg, List.mem_flatten]; exact Or.inr ⟨B[r + 1 + t - (L + 1)]'(by omega), List.getElem_mem _, hxB⟩)
                · by_cases hrLj : r < L + j
                  · have hmxB : (B[r - L]'(by omega)).getLast? = some mx := by
                      have heq : B₁[L + (r - L)]'(by omega) = B₁[r]'(by omega) := by congr 1; omega
                      rwa [← hB_get_lt (r - L) (by omega), heq]
                    by_cases h1 : r + 1 + t < L + j
                    · have hxB : x ∈ B[r + 1 + t - L]'(by omega) := by
                        rw [← hB_get_lt (r + 1 + t - L) (by omega)]; convert hx using 2; omega
                      have hB_lt : r - L + 1 < B.length := by omega
                      have hmem : B[r + 1 + t - L]'(by omega) ∈ B.drop (r - L + 1) := by
                        rw [List.mem_iff_getElem]; exact ⟨t, by simp only [List.length_drop]; omega, by simp only [List.getElem_drop]; congr 1; omega⟩
                      exact hB_dom (r - L) (by omega) mx hmxB _ hmem x hxB
                    · by_cases h2 : r + 1 + t = L + j
                      · have hxS : x ∈ bStar := by
                          have heq : B₁[r + 1 + t]'hrt = B₁[L + j]'(by omega) := by congr 1
                          rwa [← hStar_get, ← heq]
                        have hx_le := le_of_mem_getLast? hbStar_valid.2.1 hmxStar x hxS
                        have hlt := hlt_j (r - L) (by omega) mx hmxB
                        omega
                      · have hxB : x ∈ B[r + 1 + t - (L + 1)]'(by omega) := by
                          rw [← hB_get_ge (r + 1 + t - (L + 1)) (by omega) (by omega)]; convert hx using 2; omega
                        have hB_lt : r - L + 1 < B.length := by omega
                        have hmem : B[r + 1 + t - (L + 1)]'(by omega) ∈ B.drop (r - L + 1) := by
                          rw [List.mem_iff_getElem]; exact ⟨r + 1 + t - (L + 1) - (r - L + 1), by simp only [List.length_drop]; omega, by simp only [List.getElem_drop]; congr 1; omega⟩
                        exact hB_dom (r - L) (by omega) mx hmxB _ hmem x hxB
                  · by_cases hrEq : r = L + j
                    · have hmxS : bStar.getLast? = some mx := by rw [← hStar_get]; exact (by subst hrEq; exact hmx)
                      rw [hmxStar] at hmxS; cases hmxS
                      have hxB : x ∈ B[j + t]'(by omega) := by
                        rw [← hB_get_ge (j + t) (by omega) (by omega)]; convert hx using 2; omega
                      have hbv := h.1.2.2.1 (0, B) (by simp) _ (List.getElem_mem (by omega : j + t < B.length))
                      obtain ⟨my, hmy⟩ : ∃ my, (B[j + t]'(by omega)).getLast? = some my :=
                        Option.ne_none_iff_exists'.1 (by rw [ne_eq, List.getLast?_eq_none_iff]; exact hbv.1)
                      have hx_le := le_of_mem_getLast? hbv.2.1 hmy x hxB
                      have hmy_lt := hge_j (j + t) (by omega) (by omega) my hmy
                      omega
                    · have hmxB : (B[r - (L + 1)]'(by omega)).getLast? = some mx := by
                        have heq : B₁[L + 1 + (r - (L + 1))]'(by omega) = B₁[r]'(by omega) := by congr 1; omega
                        rwa [← hB_get_ge (r - (L + 1)) (by omega) (by omega), heq]
                      have hxB : x ∈ B[r + 1 + t - (L + 1)]'(by omega) := by
                        rw [← hB_get_ge (r + 1 + t - (L + 1)) (by omega) (by omega)]; convert hx using 2; omega
                      have hB_lt : r - (L + 1) + 1 < B.length := by omega
                      have hmem : B[r + 1 + t - (L + 1)]'(by omega) ∈ B.drop (r - (L + 1) + 1) := by
                        rw [List.mem_iff_getElem]; exact ⟨t, by simp only [List.length_drop]; omega, by simp only [List.getElem_drop]; congr 1; omega⟩
                      exact hB_dom (r - (L + 1)) (by omega) mx hmxB _ hmem x hxB
              rw [segsDom_singleton]
              intro r hr mx hmx b₂ hb₂ x hx
              simp only [B₀, List.length_map] at hr
              simp only [B₀, List.getElem_map] at hmx
              cases hlast : B₁[r].getLast? with
              | none => simp [List.getLast?_map, hlast] at hmx
              | some mx0 =>
                rw [List.getLast?_map, hlast] at hmx; simp at hmx
                simp only [B₀, ← List.map_drop, List.mem_map] at hb₂
                obtain ⟨b₀, hb₀, rfl⟩ := hb₂
                rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
                have := hdom_B₁ r hr mx0 hlast b₀ hb₀ x₀ hx₀
                have hmx0_pos := hB₁_ge2 B₁[r] (List.getElem_mem _) mx0 (List.mem_of_getLast? hlast)
                have hx0_pos := hB₁_ge2 b₀ (List.mem_of_mem_drop hb₀) x₀ hx₀
                omega
            · intro s hs r hr mx hmx x hx
              simp only [unshiftSegs, List.mem_map] at hs; obtain ⟨s₀, hs₀, rfl⟩ := hs
              simp only [unshiftSeg, List.length_map] at hr
              simp only [unshiftSeg, List.getElem_map] at hmx
              cases hlast : s₀.2[r].getLast? with
              | none => simp [List.getLast?_map, hlast] at hmx
              | some mx0 =>
                rw [List.getLast?_map, hlast] at hmx; simp at hmx
                have hmx0_pos : 2 ≤ mx0 := hpref_fl_pos mx0 (by
                  rw [flattenSegs, List.mem_flatMap]
                  exact ⟨s₀, hs₀, by simp [flattenSeg, List.mem_flatten]; exact Or.inr ⟨s₀.2[r], List.getElem_mem _, List.mem_of_getLast? hlast⟩⟩)
                simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.mem_cons] at hx
                rcases hx with rfl | hx
                · omega
                · rw [List.mem_flatten] at hx; obtain ⟨b', hb', hxb'⟩ := hx
                  simp only [B₀, List.mem_map] at hb'; obtain ⟨b₀, hb₀, rfl⟩ := hb'
                  rw [List.mem_map] at hxb'; obtain ⟨x₀, hx₀, rfl⟩ := hxb'
                  have hb₀_KB : b₀ ∈ K ∨ b₀ ∈ B := List.mem_append.1 (hB₁_perm.mem_iff.1 hb₀)
                  have hx0_mem : x₀ ∈ flattenSegs [(1, K), (0, B)] := by
                    simp only [flattenSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                      flattenSeg, List.mem_append, List.mem_cons, List.mem_flatten]
                    rcases hb₀_KB with hK' | hB'
                    · exact Or.inl (Or.inr ⟨b₀, hK', hx₀⟩)
                    · exact Or.inr (Or.inr ⟨b₀, hB', hx₀⟩)
                  have := hdom_pkb.2.2 s₀ hs₀ r hr mx0 hlast x₀ hx0_mem
                  have hx0_pos := hB₁_ge2 b₀ hb₀ x₀ hx₀
                  omega
          · simp only [ss₀, segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, B₀, List.length_map, hB₁_len]; omega
        have hm_le : m ≤ n + 1 := by
          have := SegsSet_label_le hss₀_valid.1; rwa [hss₀_valid.2] at this
        simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_range, Set.mem_image]
        refine ⟨m, ⟨hm_ge, hm_le⟩, j, hj_lt, ss₀, hss₀_valid, ?_⟩
        rw [hss_eq]
        simp only [ss₀]
        rw [expII_append]; dsimp only
        have hB₀_shift : B₀.map (List.map (· + 1)) = B₁ :=
          map_blocks_sub_add (fun b hb x hx => by have := hB₁_ge2 b hb x hx; omega)
        rw [hB₀_shift]
        have hsIdx_eq : B₁.length - k - 1 = Kinit.length := by
          simp only [hB₁_len, m, Kinit, List.length_dropLast]; omega
        rw [hsIdx_eq]
        have hgetD_star : B₁.getD (Kinit.length + j) [] = bStar := by
          have hlt : Kinit.length + j < B₁.length := by
            simp only [hB₁_len, m, Kinit, List.length_dropLast]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          simp only [B₁, List.append_assoc]
          rw [List.getElem_append_right (by omega : Kinit.length ≤ Kinit.length + j), List.getElem_append_right (by simp [hBlen] <;> omega),
              List.getElem_append_left (by simp [hBlen] <;> omega)]
          have hlt_tk : (B.take j).length = j := by simp [hBlen]; omega
          simp only [Nat.add_sub_cancel_left, hlt_tk, Nat.sub_self, List.getElem_singleton]
        rw [hgetD_star]
        congr 1
        · exact shiftSegs_unshiftSegs pref (fun x hx => by have := hpref_fl_pos x hx; omega)
        · congr 1
          · congr 1
            have htk : B₁.take Kinit.length = Kinit := by
              simp only [B₁, List.append_assoc]; exact List.take_left
            rw [htk]; exact hK_split
          · congr 1; congr 1
            have hdrop_K : B₁.drop Kinit.length = B.take j ++ [bStar] ++ B.drop j := by
              simp only [B₁, List.append_assoc]; exact List.drop_left
            have htk_j : (B₁.drop Kinit.length).take j = B.take j := by
              rw [hdrop_K, List.append_assoc]
              have hlen_t : (B.take j).length = j := by simp [hBlen]; omega
              exact List.take_left' hlen_t
            have hdrop_j1 : B₁.drop (Kinit.length + j + 1) = B.drop j := by
              have h1 : B₁.drop (Kinit.length + j + 1) = (B₁.drop Kinit.length).drop (j + 1) := by
                rw [List.drop_drop, Nat.add_assoc]
              rw [h1, hdrop_K]
              have hlen_t : (B.take j ++ [bStar]).length = j + 1 := by simp [hBlen]; omega
              exact List.drop_left' hlen_t
            rw [htk_j, hdrop_j1, List.take_append_drop]
    · simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.mem_cons] at h1_last
      have h1_B : 1 ∈ B.flatten := by
        rcases h1_last with h0 | h1
        · omega
        · exact h1
      rw [List.mem_flatten] at h1_B
      obtain ⟨bp, hbp_mem, h1_bp⟩ := h1_B
      rw [List.mem_iff_getElem] at hbp_mem
      obtain ⟨p, hp, rfl⟩ := hbp_mem
      have hbv_p := h.1.2.2.1 (0, B) (by simp) (B[p]'hp) (List.getElem_mem hp)
      have hbp_head : ∃ rest, B[p]'hp = 1 :: rest := by
        cases hbp_eq : B[p]'hp with
        | nil => exact absurd hbp_eq hbv_p.1
        | cons a rest =>
          rw [hbp_eq] at h1_bp
          have hpw := hbv_p.2.1; rw [hbp_eq, List.pairwise_cons] at hpw
          have ha1 : 1 ≤ a := hB_pos _ (List.getElem_mem hp) a (by rw [hbp_eq]; exact List.mem_cons_self)
          rcases List.mem_cons.1 h1_bp with rfl | h1_r
          · exact ⟨rest, rfl⟩
          · have := hpw.1 1 h1_r; omega
      obtain ⟨rest, hbp_eq⟩ := hbp_head
      have hinit_ge2 : ∀ s ∈ segPref, 2 ≤ s.1 := by
        intro s hs
        have hs1 := hinit_pos s hs
        have hne1 : s.1 ≠ 1 := by
          intro h1; rw [flattenSegs_append] at hnd
          have hnd_12 := (List.nodup_append.1 hnd).2.2
          exact hnd_12 1 (List.mem_flatMap.2 ⟨s, hs, by simp [flattenSeg, h1]⟩)
            1 (by simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.mem_cons, List.mem_flatten]; exact Or.inr ⟨B[p]'hp, List.getElem_mem hp, h1_bp⟩) rfl
        omega
      have hinit_fl_ge2 : ∀ x ∈ flattenSegs segPref, 2 ≤ x := by
        intro x hx
        rw [flattenSegs, List.mem_flatMap] at hx; obtain ⟨s, hs, hxs⟩ := hx
        have := flattenSeg_ge s (h.1.2.2.1 s (List.mem_append_left _ hs)) x hxs
        have := hinit_ge2 s hs; omega
      have hpw_init : (segPref.map Prod.fst).Pairwise (· > ·) := by
        have hpw := h.1.2.1; rw [List.map_append, List.pairwise_append] at hpw; exact hpw.1
      have hbv_init : ∀ s ∈ segPref, blocksValid s.1 s.2 :=
        fun s hs => h.1.2.2.1 s (List.mem_append_left _ hs)
      cases rest with
      | nil =>
        left; left; left
        have hp_last : p + 1 = k := by
          by_contra hne
          have hlt : p + 1 < B.length := by omega
          have hdomB := (segsDom_singleton 0 B).1 hdom_all.2.1
          have hlast1 : (B[p]'hp).getLast? = some 1 := by rw [hbp_eq]; rfl
          have hb_next := h.1.2.2.1 (0, B) (by simp) (B[p + 1]'hlt) (List.getElem_mem hlt)
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hb_next.1
          have hmem : B[p + 1]'hlt ∈ B.drop (p + 1) := by
            rw [List.mem_iff_getElem]; exact ⟨0, by simp <;> omega, by simp⟩
          have hx_lt := hdomB p hlt 1 hlast1 _ hmem x hx
          have hx_ge := hB_pos _ (List.getElem_mem hlt) x hx
          omega
        set Binit := B.take p
        have hB_split : B = Binit ++ [[1]] := by
          have h1 := List.take_append_drop p B
          have h2 : B.drop p = [B[p]'hp] := by
            rw [List.drop_eq_getElem_cons hp]
            have : B.drop (p + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [this]
          rw [h2, hbp_eq] at h1; exact h1.symm
        have hBinit_ge2 : ∀ b ∈ Binit, ∀ x ∈ b, 2 ≤ x := by
          intro b hb x hx
          have hx1 := hB_pos b (List.mem_of_mem_take hb) x hx
          have hne1 : x ≠ 1 := by
            intro hxeq; subst hxeq
            rw [flattenSegs_append] at hnd
            have hnd_r := (List.nodup_append.1 hnd).2.1
            simp only [flattenSegs, List.flatMap_singleton, flattenSeg] at hnd_r
            rw [hB_split] at hnd_r
            simp only [List.flatten_append, List.flatten_singleton] at hnd_r
            have hnd_b := (List.nodup_append.1 (List.nodup_cons.1 hnd_r).2).2.2
            exact hnd_b 1 (List.mem_flatten.2 ⟨b, hb, hx⟩) 1 List.mem_cons_self rfl
          omega
        set B₀ := Binit.map (List.map (· - 1))
        set ss₀ := unshiftSegs segPref ++ [(0, B₀)]
        refine ⟨ss₀, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
        · have hfl_ss₀ : (flattenSegs ss₀).map (· + 1) = flattenSegs segPref ++ (1 :: Binit.flatten) := by
            rw [flattenSegs_append, List.map_append, flattenSegs_unshiftSegs]
            simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.map_cons, B₀]
            congr 1
            · exact map_sub_one_add_one (fun x hx => by have := hinit_fl_ge2 x hx; omega)
            · congr 1
              rw [← List.map_flatten]
              exact map_sub_one_add_one (fun x hx => by
                rw [List.mem_flatten] at hx; obtain ⟨b, hb, hxb⟩ := hx
                have := hBinit_ge2 b hb x hxb; omega)
          have hrel : (flattenSegs (segPref ++ [(0, B)])).Perm (0 :: (flattenSegs ss₀).map (· + 1)) := by
            rw [hfl_ss₀, flattenSegs_append, hB_split]
            simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.flatten_append, List.flatten_singleton]
            have h1 : (0 :: (Binit.flatten ++ [1])).Perm (0 :: 1 :: Binit.flatten) :=
              (List.perm_append_singleton 1 Binit.flatten).cons 0
            exact (h1.append_left _).trans List.perm_middle
          have hperm_ss := h.1.1
          rw [range_succ_eq_cons_mapB (n + 1)] at hperm_ss
          exact perm_of_map_add_one ((hrel.symm.trans hperm_ss).cons_inv)
        · rw [List.map_append, List.pairwise_append]
          refine ⟨pairwise_unshiftSegs hpw_init (fun s hs => by have := hinit_ge2 s hs; omega), by simp, ?_⟩
          intro a ha b hb
          simp only [unshiftSegs, List.map_map, Function.comp_def, unshiftSeg, List.mem_map] at ha
          obtain ⟨s, hs, rfl⟩ := ha; have := hinit_ge2 s hs; simp at hb; subst hb; omega
        · intro s hs
          rw [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · exact blocksValid_unshiftSegs hbv_init (fun s' hs' => by have := hinit_ge2 s' hs'; omega) s hs
          · exact blocksValid_unshift (fun b hb => ⟨(h.1.2.2.1 (0, B) (by simp) b (List.mem_of_mem_take hb)).1,
              (h.1.2.2.1 (0, B) (by simp) b (List.mem_of_mem_take hb)).2.1, hBinit_ge2 b hb⟩)
        · rw [segsDom_append_iff]
          refine ⟨segsDom_unshiftSegs hdom_all.1 (fun x hx => by have := hinit_fl_ge2 x hx; omega), ?_, ?_⟩
          · rw [segsDom_singleton]
            intro r hr mx hmx b₂ hb₂ x hx
            simp only [B₀, Binit, List.length_map, List.length_take] at hr
            have hr_p : r + 1 < p := by omega
            simp only [B₀, Binit, List.getElem_map, List.getElem_take] at hmx
            cases hlast : (B[r]'(by omega)).getLast? with
            | none => simp [List.getLast?_map, hlast] at hmx
            | some mx0 =>
              rw [List.getLast?_map, hlast] at hmx; simp at hmx
              simp only [B₀, ← List.map_drop, List.mem_map] at hb₂
              obtain ⟨b₀, hb₀, rfl⟩ := hb₂
              rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
              have hb₀_drop : b₀ ∈ B.drop (r + 1) := by
                rw [List.mem_iff_getElem] at hb₀ ⊢
                obtain ⟨t, ht, rfl⟩ := hb₀
                refine ⟨t, by simp [Binit] at ht; simp <;> omega, ?_⟩
                simp only [Binit, List.getElem_drop, List.getElem_take]
              have := (segsDom_singleton 0 B).1 hdom_all.2.1 r (by omega) mx0 hlast b₀ hb₀_drop x₀ hx₀
              have hmx0_pos := hBinit_ge2 (B[r]'(by omega)) (by rw [List.mem_iff_getElem]; exact ⟨r, by simp [Binit] <;> omega, by simp [Binit]⟩) mx0 (List.mem_of_getLast? hlast)
              have hx0_pos := hBinit_ge2 b₀ (List.mem_of_mem_drop hb₀) x₀ hx₀
              omega
          · intro s hs r hr mx hmx x hx
            simp only [unshiftSegs, List.mem_map] at hs; obtain ⟨s₀, hs₀, rfl⟩ := hs
            simp only [unshiftSeg, List.length_map] at hr
            simp only [unshiftSeg, List.getElem_map] at hmx
            cases hlast : s₀.2[r].getLast? with
            | none => simp [List.getLast?_map, hlast] at hmx
            | some mx0 =>
              rw [List.getLast?_map, hlast] at hmx; simp at hmx
              have hmx0_pos : 2 ≤ mx0 := hinit_fl_ge2 mx0 (by
                rw [flattenSegs, List.mem_flatMap]
                exact ⟨s₀, hs₀, by simp [flattenSeg, List.mem_flatten]; exact Or.inr ⟨s₀.2[r], List.getElem_mem _, List.mem_of_getLast? hlast⟩⟩)
              simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.mem_cons] at hx
              rcases hx with rfl | hx
              · omega
              · rw [List.mem_flatten] at hx; obtain ⟨b', hb', hxb'⟩ := hx
                simp only [B₀, List.mem_map] at hb'; obtain ⟨b₀, hb₀, rfl⟩ := hb'
                rw [List.mem_map] at hxb'; obtain ⟨x₀, hx₀, rfl⟩ := hxb'
                have hx0_mem : x₀ ∈ flattenSegs [(0, B)] := by
                  simp [flattenSegs, flattenSeg, List.mem_flatten]; exact Or.inr ⟨b₀, List.mem_of_mem_take hb₀, hx₀⟩
                have := hdom_all.2.2 s₀ hs₀ r hr mx0 hlast x₀ hx0_mem
                have hx0_pos := hBinit_ge2 b₀ hb₀ x₀ hx₀
                omega
        · simp only [ss₀, segsLabel, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, B₀, Binit, List.length_map, List.length_take, hBlen]; omega
        · simp only [ss₀, expIV, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append, List.reverse_reverse]
          congr 1
          · exact shiftSegs_unshiftSegs segPref (fun x hx => by have := hinit_fl_ge2 x hx; omega)
          · congr 1; congr 1
            rw [map_blocks_sub_add (fun b hb x hx => by have := hBinit_ge2 b hb x hx; omega), ← hB_split]
      | cons a rest' =>
        left; right
        set bTail := a :: rest'
        set B₁ := B.take p ++ [bTail] ++ B.drop (p + 1)
        have hB₁_len : B₁.length = k := by simp [B₁, hBlen]; omega
        have hB_split : B = B.take p ++ [1 :: bTail] ++ B.drop (p + 1) := by
          calc B = B.take p ++ B.drop p := (List.take_append_drop p B).symm
            _ = B.take p ++ (B[p]'hp :: B.drop (p + 1)) := by rw [List.drop_eq_getElem_cons hp]
            _ = B.take p ++ [1 :: bTail] ++ B.drop (p + 1) := by rw [hbp_eq]; simp [List.append_assoc]
        have hB₁_ge2 : ∀ b ∈ B₁, ∀ x ∈ b, 2 ≤ x := by
          intro b hb x hx
          have hx_ge1 : 1 ≤ x := by
            simp only [B₁, List.mem_append, List.mem_singleton] at hb
            rcases hb with (hb | rfl) | hb
            · exact hB_pos b (List.mem_of_mem_take hb) x hx
            · exact hB_pos _ (List.getElem_mem hp) x (by rw [hbp_eq]; exact List.mem_cons_of_mem _ hx)
            · exact hB_pos b (List.mem_of_mem_drop hb) x hx
          have hne1 : x ≠ 1 := by
            intro hxeq; subst hxeq
            rw [flattenSegs_append] at hnd
            have hnd_r := (List.nodup_append.1 hnd).2.1
            simp only [flattenSegs, List.flatMap_singleton, flattenSeg] at hnd_r
            rw [hB_split] at hnd_r
            simp only [List.flatten_append, List.flatten_singleton] at hnd_r
            have hnd_b := (List.nodup_cons.1 hnd_r).2
            simp only [B₁, List.mem_append, List.mem_singleton] at hb
            rcases hb with (hb | rfl) | hb
            · have := (List.nodup_append.1 (List.nodup_append.1 hnd_b).1).2.2
              exact this 1 (List.mem_flatten.2 ⟨b, hb, hx⟩) 1 List.mem_cons_self rfl
            · have hnd_m := (List.nodup_append.1 (List.nodup_append.1 hnd_b).1).2.1
              exact (List.nodup_cons.1 hnd_m).1 hx
            · have := (List.nodup_append.1 hnd_b).2.2
              exact this 1 (List.mem_append_right _ List.mem_cons_self) 1 (List.mem_flatten.2 ⟨b, hb, hx⟩) rfl
          omega
        have hB₁_valid : ∀ b ∈ B₁, b ≠ [] ∧ b.Pairwise (· < ·) ∧ ∀ x ∈ b, 2 ≤ x := by
          intro b hb
          refine ⟨?_, ?_, hB₁_ge2 b hb⟩
          · simp only [B₁, List.mem_append, List.mem_singleton] at hb
            rcases hb with (hb | rfl) | hb
            · exact (h.1.2.2.1 (0, B) (by simp) b (List.mem_of_mem_take hb)).1
            · exact List.cons_ne_nil _ _
            · exact (h.1.2.2.1 (0, B) (by simp) b (List.mem_of_mem_drop hb)).1
          · simp only [B₁, List.mem_append, List.mem_singleton] at hb
            rcases hb with (hb | rfl) | hb
            · exact (h.1.2.2.1 (0, B) (by simp) b (List.mem_of_mem_take hb)).2.1
            · have := hbv_p.2.1; rw [hbp_eq, List.pairwise_cons] at this; exact this.2
            · exact (h.1.2.2.1 (0, B) (by simp) b (List.mem_of_mem_drop hb)).2.1
        set B₀ := B₁.map (List.map (· - 1))
        set ss₀ := unshiftSegs segPref ++ [(0, B₀)]
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image]
        refine ⟨p, by omega, ss₀, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
        · have hfl_ss₀ : (flattenSegs ss₀).map (· + 1) = flattenSegs segPref ++ (1 :: B₁.flatten) := by
            rw [flattenSegs_append, List.map_append, flattenSegs_unshiftSegs]
            simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.map_cons, B₀]
            congr 1
            · exact map_sub_one_add_one (fun x hx => by have := hinit_fl_ge2 x hx; omega)
            · congr 1
              rw [← List.map_flatten]
              exact map_sub_one_add_one (fun x hx => by
                rw [List.mem_flatten] at hx; obtain ⟨b, hb, hxb⟩ := hx
                have := hB₁_ge2 b hb x hxb; omega)
          have hrel : (flattenSegs (segPref ++ [(0, B)])).Perm (0 :: (flattenSegs ss₀).map (· + 1)) := by
            rw [hfl_ss₀, flattenSegs_append, hB_split]
            simp only [flattenSegs, List.flatMap_singleton, flattenSeg, B₁, List.flatten_append,
              List.flatten_singleton, List.append_assoc, List.cons_append]
            have h1 : ((B.take p).flatten ++ 1 :: (bTail ++ (B.drop (p + 1)).flatten)).Perm
                (1 :: ((B.take p).flatten ++ (bTail ++ (B.drop (p + 1)).flatten))) := List.perm_middle
            exact ((h1.cons 0).append_left _).trans List.perm_middle
          have hperm_ss := h.1.1
          rw [range_succ_eq_cons_mapB (n + 1)] at hperm_ss
          exact perm_of_map_add_one ((hrel.symm.trans hperm_ss).cons_inv)
        · rw [List.map_append, List.pairwise_append]
          refine ⟨pairwise_unshiftSegs hpw_init (fun s hs => by have := hinit_ge2 s hs; omega), by simp, ?_⟩
          intro a ha b hb
          simp only [unshiftSegs, List.map_map, Function.comp_def, unshiftSeg, List.mem_map] at ha
          obtain ⟨s, hs, rfl⟩ := ha; have := hinit_ge2 s hs; simp at hb; subst hb; omega
        · intro s hs
          rw [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · exact blocksValid_unshiftSegs hbv_init (fun s' hs' => by have := hinit_ge2 s' hs'; omega) s hs
          · exact blocksValid_unshift hB₁_valid
        · rw [segsDom_append_iff]
          refine ⟨segsDom_unshiftSegs hdom_all.1 (fun x hx => by have := hinit_fl_ge2 x hx; omega), ?_, ?_⟩
          · rw [segsDom_singleton]
            have hget_B₁ : ∀ i (hi : i < k), B₁[i]'(by omega) = if i = p then bTail else B[i]'(by omega) := by
              intro i hi
              by_cases hlt : i < p
              · have hne : i ≠ p := by omega
                simp only [hne, ↓reduceIte, B₁, List.append_assoc]
                rw [List.getElem_append_left (by simp [hBlen] <;> omega), List.getElem_take]
              · by_cases heq : i = p
                · subst heq; simp only [↓reduceIte, B₁]
                  rw [List.getElem_append_left (by simp [hBlen] <;> omega), List.getElem_append_right (by simp [hBlen] <;> omega)]
                  have htk : (B.take i).length = i := by simp [hBlen]; omega
                  simp only [htk, Nat.sub_self, List.getElem_singleton]
                · simp only [heq, ↓reduceIte, B₁]
                  rw [List.getElem_append_right (by simp [hBlen] <;> omega), List.getElem_drop]
                  have htk : (B.take p ++ [bTail]).length = p + 1 := by simp [hBlen]; omega
                  have heq_idx : p + 1 + (i - (B.take p ++ [bTail]).length) = i := by omega
                  simp only [heq_idx]
            intro r hr mx hmx b₂ hb₂ x hx
            simp only [B₀, List.length_map] at hr
            simp only [B₀, List.getElem_map] at hmx
            cases hlast : B₁[r].getLast? with
            | none => simp [List.getLast?_map, hlast] at hmx
            | some mx0 =>
              rw [List.getLast?_map, hlast] at hmx; simp at hmx
              have hlast_B : (B[r]'(by omega)).getLast? = some mx0 := by
                rw [hget_B₁ r (by omega)] at hlast
                split_ifs at hlast with heq
                · subst heq; rw [hbp_eq, List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact hlast
                · exact hlast
              simp only [B₀, ← List.map_drop, List.mem_map] at hb₂
              obtain ⟨b₀, hb₀, rfl⟩ := hb₂
              rw [List.mem_map] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
              rw [List.mem_iff_getElem] at hb₀
              obtain ⟨t, ht, rfl⟩ := hb₀
              rw [List.getElem_drop] at hx₀
              have hrt : r + 1 + t < k := by simp only [List.length_drop] at ht; omega
              have hx₀_B : x₀ ∈ B[r + 1 + t]'(by omega) := by
                rw [hget_B₁ (r + 1 + t) hrt] at hx₀
                split_ifs at hx₀ with heq
                · have : B[r + 1 + t]'(by omega) = B[p]'hp := by congr 1
                  rw [this, hbp_eq]; exact List.mem_cons_of_mem _ hx₀
                · exact hx₀
              have hmem_drop : B[r + 1 + t]'(by omega) ∈ B.drop (r + 1) := by
                rw [List.mem_iff_getElem]; exact ⟨t, by simp [hBlen] <;> omega, by simp⟩
              have := (segsDom_singleton 0 B).1 hdom_all.2.1 r (by omega) mx0 hlast_B _ hmem_drop x₀ hx₀_B
              have hmx0_pos := hB₁_ge2 B₁[r] (List.getElem_mem _) mx0 (List.mem_of_getLast? hlast)
              have hx0_pos := hB₁_ge2 (B₁.drop (r + 1))[t] (List.mem_of_mem_drop (List.getElem_mem ht)) x₀ (by rw [List.getElem_drop]; exact hx₀)
              omega
          · intro s hs r hr mx hmx x hx
            simp only [unshiftSegs, List.mem_map] at hs; obtain ⟨s₀, hs₀, rfl⟩ := hs
            simp only [unshiftSeg, List.length_map] at hr
            simp only [unshiftSeg, List.getElem_map] at hmx
            cases hlast : s₀.2[r].getLast? with
            | none => simp [List.getLast?_map, hlast] at hmx
            | some mx0 =>
              rw [List.getLast?_map, hlast] at hmx; simp at hmx
              have hmx0_pos : 2 ≤ mx0 := hinit_fl_ge2 mx0 (by
                rw [flattenSegs, List.mem_flatMap]
                exact ⟨s₀, hs₀, by simp [flattenSeg, List.mem_flatten]; exact Or.inr ⟨s₀.2[r], List.getElem_mem _, List.mem_of_getLast? hlast⟩⟩)
              simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.mem_cons] at hx
              rcases hx with rfl | hx
              · omega
              · rw [List.mem_flatten] at hx; obtain ⟨b', hb', hxb'⟩ := hx
                simp only [B₀, List.mem_map] at hb'; obtain ⟨b₀, hb₀, rfl⟩ := hb'
                rw [List.mem_map] at hxb'; obtain ⟨x₀, hx₀, rfl⟩ := hxb'
                have hx0_mem : x₀ ∈ flattenSegs [(0, B)] := by
                  simp only [flattenSegs, List.flatMap_singleton, flattenSeg, List.mem_cons, List.mem_flatten]
                  right
                  simp only [B₁, List.mem_append, List.mem_singleton] at hb₀
                  rcases hb₀ with (hb₀ | rfl) | hb₀
                  · exact ⟨b₀, List.mem_of_mem_take hb₀, hx₀⟩
                  · exact ⟨B[p]'hp, List.getElem_mem hp, by rw [hbp_eq]; exact List.mem_cons_of_mem _ hx₀⟩
                  · exact ⟨b₀, List.mem_of_mem_drop hb₀, hx₀⟩
                have := hdom_all.2.2 s₀ hs₀ r hr mx0 hlast x₀ hx0_mem
                have hx0_pos := hB₁_ge2 b₀ hb₀ x₀ hx₀
                omega
        · simp [ss₀, segsLabel, B₀, hB₁_len]
        · simp only [ss₀]
          rw [expIII_append]; dsimp only
          have hB₀_shift : B₀.map (List.map (· + 1)) = B₁ :=
            map_blocks_sub_add (fun b hb x hx => by have := hB₁_ge2 b hb x hx; omega)
          rw [hB₀_shift]
          have hgetD_p : B₁.getD p [] = bTail := by
            have hp_lt : p < B₁.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt, Option.getD_some]
            simp only [B₁]
            rw [List.getElem_append_left (by simp [hBlen] <;> omega), List.getElem_append_right (by simp [hBlen] <;> omega)]
            have htk : (B.take p).length = p := by simp [hBlen]; omega
            simp only [htk, Nat.sub_self, List.getElem_singleton]
          rw [hgetD_p]
          congr 1
          · exact shiftSegs_unshiftSegs segPref (fun x hx => by have := hinit_fl_ge2 x hx; omega)
          · congr 1; congr 1
            have htk : B₁.take p = B.take p := by
              simp only [B₁, List.append_assoc]
              have hlen_t : (B.take p).length = p := by simp [hBlen]; omega
              exact List.take_left' hlen_t
            have hdp : B₁.drop (p + 1) = B.drop (p + 1) := by
              simp only [B₁]
              have hlen_t : (B.take p ++ [bTail]).length = p + 1 := by simp [hBlen]; omega
              exact List.drop_left' hlen_t
            rw [htk, hdp, ← hB_split]
  · rintro (((⟨ss₀, hss₀, rfl⟩ | ⟨ss₀, hss₀, rfl⟩) | h3) | h4)
    · exact expIV_mem hss₀
    · exact expI_mem hss₀
    · simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image] at h3
      obtain ⟨p, hp, ss₀, hss₀, rfl⟩ := h3
      exact expIII_mem hp hss₀
    · simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_range, Set.mem_image] at h4
      obtain ⟨m, hm, j, hj, ss₀, hss₀, rfl⟩ := h4
      exact expII_mem hm.1 hj hss₀


lemma ncard_image_of_injOnB {α β : Type*} {s : Set α} {f : α → β}
    (hs : s.Finite) (hinj : Set.InjOn f s) : (f '' s).ncard = s.ncard := by
  classical
  have hfin_im : (f '' s).Finite := hs.image f
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card (f '' s) hfin_im]
  have heq : hfin_im.toFinset = hs.toFinset.image f := by ext y; simp
  rw [heq, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  exact hinj (hs.mem_toFinset.1 hx) (hs.mem_toFinset.1 hy) hxy

lemma SegsSet_finite_and_ncard (n : ℕ) :
    ∀ k, (SegsSet n k).Finite ∧ (SegsSet n k).ncard = pCatB n k := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rw [SegsSet_zero_zero]; exact ⟨Set.finite_singleton _, by simp [pCatB]⟩
    | succ k => rw [SegsSet_zero_succ]; exact ⟨Set.finite_empty, by simp [pCatB]⟩
  | succ n ih =>
    cases n with
    | zero =>
      intro k
      cases k with
      | zero => rw [SegsSet_succ_zero]; exact ⟨Set.finite_empty, by simp [pCatB]⟩
      | succ k =>
        cases k with
        | zero => rw [SegsSet_one_one]; exact ⟨Set.finite_singleton _, by simp [pCatB]⟩
        | succ k =>
          rw [SegsSet_one_ge_two]
          refine ⟨Set.finite_empty, ?_⟩
          simp [pCatB]
    | succ n =>
      intro k
      cases k with
      | zero => rw [SegsSet_succ_zero]; exact ⟨Set.finite_empty, by simp [pCatB]⟩
      | succ k =>
        rw [SegsSet_succ_decomp n k]
        set SIV := expIV '' SegsSet (n + 1) k
        set SI := expI '' SegsSet (n + 1) (k + 1)
        set SIII := ⋃ p ∈ Finset.range k, expIII p '' SegsSet (n + 1) (k + 1)
        set SII := ⋃ m ∈ Finset.Icc (k + 2) (n + 1), ⋃ j ∈ Finset.range (k + 1), expII k j '' SegsSet (n + 1) m
        have hfinIV : SIV.Finite := (ih k).1.image expIV
        have hfinI : SI.Finite := (ih (k + 1)).1.image expI
        have hfinIII : SIII.Finite :=
          (Finset.range k).finite_toSet.biUnion fun p _ => (ih (k + 1)).1.image (expIII p)
        have hfinII : SII.Finite :=
          (Finset.Icc (k + 2) (n + 1)).finite_toSet.biUnion fun m _ =>
            (Finset.range (k + 1)).finite_toSet.biUnion fun j _ => (ih m).1.image (expII k j)
        refine ⟨((hfinIV.union hfinI).union hfinIII).union hfinII, ?_⟩
        have hdisj_IV_I : Disjoint SIV SI := by
          rw [Set.disjoint_left]; rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
          exact expIV_ne_expI hs₁ hs₂ heq.symm
        have hdisj_IVI_III : Disjoint (SIV ∪ SI) SIII := by
          rw [Set.disjoint_left]; intro x hx₁ hx₂
          simp only [SIII, Set.mem_iUnion, Finset.mem_range, Set.mem_image] at hx₂
          obtain ⟨p, hp, s₂, hs₂, rfl⟩ := hx₂
          rcases hx₁ with ⟨s₁, hs₁, heq⟩ | ⟨s₁, hs₁, heq⟩
          · exact expIV_ne_expIII hp hs₁ hs₂ heq
          · exact expIII_ne_expI hs₂ hs₁ heq.symm
        have hdisj_all_II : Disjoint (SIV ∪ SI ∪ SIII) SII := by
          rw [Set.disjoint_left]; intro x hx₁ hx₂
          simp only [SII, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_range, Set.mem_image] at hx₂
          obtain ⟨m, hm, j, hj, s₂, hs₂, rfl⟩ := hx₂
          rcases hx₁ with (⟨s₁, hs₁, heq⟩ | ⟨s₁, hs₁, heq⟩) | h3
          · exact expIV_ne_expII hs₁ hs₂ heq
          · exact expI_ne_expII hs₁ hs₂ heq
          · simp only [SIII, Set.mem_iUnion, Finset.mem_range, Set.mem_image] at h3
            obtain ⟨p, hp, s₁, hs₁, heq⟩ := h3
            exact expIII_ne_expII hs₁ hs₂ heq
        rw [Set.ncard_union_eq hdisj_all_II ((hfinIV.union hfinI).union hfinIII) hfinII,
            Set.ncard_union_eq hdisj_IVI_III (hfinIV.union hfinI) hfinIII,
            Set.ncard_union_eq hdisj_IV_I hfinIV hfinI]
        have hIV_card : SIV.ncard = pCatB (n + 1) k := by
          rw [ncard_image_of_injOnB (ih k).1 (expIV_injOn (n + 1) k), (ih k).2]
        have hI_card : SI.ncard = pCatB (n + 1) (k + 1) := by
          rw [ncard_image_of_injOnB (ih (k + 1)).1 (expI_injOn (n + 1) k), (ih (k + 1)).2]
        have hbiUnion_ncard : ∀ (s : Finset ℕ) (f : ℕ → Set Segs),
            (∀ a ∈ s, (f a).Finite) →
            (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b)) →
            (⋃ a ∈ s, f a).ncard = s.sum (fun a => (f a).ncard) := by
          intro s f hf hd
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha]
            have heq_u : (⋃ x ∈ insert a s, f x) = f a ∪ (⋃ x ∈ s, f x) := by ext z; simp [or_comm]
            rw [heq_u]
            have hd' : Disjoint (f a) (⋃ x ∈ s, f x) := by
              rw [Set.disjoint_left]; intro z hza hzs
              simp only [Set.mem_iUnion] at hzs
              obtain ⟨b, hb, hzb⟩ := hzs
              exact Set.disjoint_left.1 (hd a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
                (fun h => ha (h ▸ hb))) hza hzb
            rw [Set.ncard_union_eq hd' (hf a (Finset.mem_insert_self a s))
              (s.finite_toSet.biUnion fun b hb => hf b (Finset.mem_insert_of_mem hb)),
              ihs (fun b hb => hf b (Finset.mem_insert_of_mem hb))
                (fun b hb c hc => hd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))]
        have hIII_card : SIII.ncard = k * pCatB (n + 1) (k + 1) := by
          change (⋃ p ∈ Finset.range k, expIII p '' SegsSet (n + 1) (k + 1)).ncard = _
          rw [hbiUnion_ncard (Finset.range k) (fun p => expIII p '' SegsSet (n + 1) (k + 1))
            (fun p _ => (ih (k + 1)).1.image (expIII p))
            (fun p₁ hp₁ p₂ hp₂ hne => by
              rw [Set.disjoint_left]; rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
              exact hne (expIII_params_unique (Finset.mem_range.1 hp₁) (Finset.mem_range.1 hp₂) hs₁ hs₂ heq.symm).1)]
          have hconst : ∀ p ∈ Finset.range k, (expIII p '' SegsSet (n + 1) (k + 1)).ncard = pCatB (n + 1) (k + 1) := by
            intro p hp
            have hinj : Set.InjOn (expIII p) (SegsSet (n + 1) (k + 1)) := fun s₁ hs₁ s₂ hs₂ heq =>
              (expIII_params_unique (Finset.mem_range.1 hp) (Finset.mem_range.1 hp) hs₁ hs₂ heq).2
            rw [ncard_image_of_injOnB (ih (k + 1)).1 hinj, (ih (k + 1)).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hII_card : SII.ncard = (k + 1) * (Finset.Icc (k + 2) (n + 1)).sum (fun m => pCatB (n + 1) m) := by
          change (⋃ m ∈ Finset.Icc (k + 2) (n + 1), ⋃ j ∈ Finset.range (k + 1), expII k j '' SegsSet (n + 1) m).ncard = _
          rw [hbiUnion_ncard (Finset.Icc (k + 2) (n + 1))
            (fun m => ⋃ j ∈ Finset.range (k + 1), expII k j '' SegsSet (n + 1) m)
            (fun m _ => (Finset.range (k + 1)).finite_toSet.biUnion fun j _ => (ih m).1.image (expII k j))
            (fun m₁ hm₁ m₂ hm₂ hne => by
              rw [Set.disjoint_left]; intro x hx₁ hx₂
              simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image] at hx₁ hx₂
              obtain ⟨j₁, hj₁, s₁, hs₁, rfl⟩ := hx₁
              obtain ⟨j₂, hj₂, s₂, hs₂, heq⟩ := hx₂
              exact hne (expII_params_unique (Finset.mem_Icc.1 hm₁).1 (Finset.mem_Icc.1 hm₂).1 hj₁ hj₂ hs₁ hs₂ heq.symm).1)]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          rw [hbiUnion_ncard (Finset.range (k + 1))
            (fun j => expII k j '' SegsSet (n + 1) m)
            (fun j _ => (ih m).1.image (expII k j))
            (fun j₁ hj₁ j₂ hj₂ hne => by
              rw [Set.disjoint_left]; rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
              exact hne (expII_params_unique (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hm).1
                (Finset.mem_range.1 hj₁) (Finset.mem_range.1 hj₂) hs₁ hs₂ heq.symm).2.1)]
          have hconst : ∀ j ∈ Finset.range (k + 1), (expII k j '' SegsSet (n + 1) m).ncard = pCatB (n + 1) m := by
            intro j hj
            have hinj : Set.InjOn (expII k j) (SegsSet (n + 1) m) := fun s₁ hs₁ s₂ hs₂ heq =>
              (expII_params_unique (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hm).1
                (Finset.mem_range.1 hj) (Finset.mem_range.1 hj) hs₁ hs₂ heq).2.2
            rw [ncard_image_of_injOnB (ih m).1 hinj, (ih m).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [hIV_card, hI_card, hIII_card, hII_card]
        conv_rhs => unfold pCatB
        by_cases hkn : k + 1 ≤ n + 1
        · have hIcc : Finset.Icc (k + 1) (n + 1) = insert (k + 1) (Finset.Icc (k + 2) (n + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : k + 1 ∉ Finset.Icc (k + 2) (n + 1) := by simp
          rw [hIcc, Finset.sum_insert hnotmem]; ring
        · have hIcc1 : Finset.Icc (k + 1) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          have hIcc2 : Finset.Icc (k + 2) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
          have hzero : pCatB (n + 1) (k + 1) = 0 := by
            rw [← (ih (k + 1)).2]
            have hemp : SegsSet (n + 1) (k + 1) = ∅ := by
              ext s; simp only [Set.mem_empty_iff_false, iff_false]
              intro hs; have := SegsSet_label_le hs.1; rw [hs.2] at this; omega
            rw [hemp]; simp
          rw [hIcc1, hIcc2, hzero]; simp

lemma IsValidSegs_ncard (n : ℕ) :
    ({ss : Segs | IsValidSegs n ss}).Finite ∧
    ({ss : Segs | IsValidSegs n ss}).ncard = (Finset.range (n + 1)).sum (fun k => pCatB n k) := by
  have heq : {ss : Segs | IsValidSegs n ss} = ⋃ k ∈ Finset.range (n + 1), SegsSet n k := by
    ext ss; simp only [Set.mem_setOf_eq, Set.mem_iUnion, SegsSet, Finset.mem_range]
    constructor
    · intro h; exact ⟨segsLabel ss, Nat.lt_succ_of_le (SegsSet_label_le h), h, rfl⟩
    · rintro ⟨_, _, h, _⟩; exact h
  rw [heq]
  have hfin : (⋃ k ∈ Finset.range (n + 1), SegsSet n k).Finite :=
    (Finset.range (n + 1)).finite_toSet.biUnion fun k _ => (SegsSet_finite_and_ncard n k).1
  refine ⟨hfin, ?_⟩
  have hbiUnion : ∀ (s : Finset ℕ), (⋃ k ∈ s, SegsSet n k).ncard = s.sum (fun k => pCatB n k) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs =>
      rw [Finset.sum_insert ha]
      have heq_u : (⋃ k ∈ insert a s, SegsSet n k) = SegsSet n a ∪ (⋃ k ∈ s, SegsSet n k) := by
        ext z; simp [or_comm]
      rw [heq_u]
      have hd : Disjoint (SegsSet n a) (⋃ k ∈ s, SegsSet n k) := by
        rw [Set.disjoint_left]; rintro ss ⟨_, h1⟩ hx
        simp only [Set.mem_iUnion, SegsSet, Set.mem_setOf_eq] at hx
        obtain ⟨k, hk, _, h2⟩ := hx; exact ha (by rw [← h1, h2]; exact hk)
      rw [Set.ncard_union_eq hd (SegsSet_finite_and_ncard n a).1
        (s.finite_toSet.biUnion fun k _ => (SegsSet_finite_and_ncard n k).1),
        (SegsSet_finite_and_ncard n a).2, ihs]
  exact hbiUnion (Finset.range (n + 1))

lemma Av1324B_ncard (n : ℕ) :
    ({l : List ℕ | l.Perm (List.range n) ∧ Av1324B l}).Finite ∧
    ({l : List ℕ | l.Perm (List.range n) ∧ Av1324B l}).ncard =
      (Finset.range (n + 1)).sum (fun k => pCatB n k) := by
  have him : flattenSegs '' {ss : Segs | IsValidSegs n ss} =
      {l : List ℕ | l.Perm (List.range n) ∧ Av1324B l} := by
    ext l
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨ss, hss, rfl⟩; exact ⟨hss.1, flattenSegs_av1324 hss⟩
    · rintro ⟨hp, hav⟩; exact flattenSegs_surj hp hav
  rw [← him]
  have ⟨hfin, hcard⟩ := IsValidSegs_ncard n
  refine ⟨hfin.image flattenSegs, ?_⟩
  rw [ncard_image_of_injOnB hfin (fun s₁ h₁ s₂ h₂ heq => flattenSegs_injOn n h₁ h₂ heq), hcard]

-- Piece C: Callan trees and their powered Catalan enumeration

inductive CTree : Type
  | node (val : ℕ) (children : List CTree) : CTree

def CTree.val : CTree → ℕ
  | .node v _ => v

def CTree.children : CTree → List CTree
  | .node _ cs => cs

lemma sizeOf_lt_node {v : ℕ} {cs : List CTree} {c : CTree} (hc : c ∈ cs) :
    sizeOf c < sizeOf (CTree.node v cs) := by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
  simp only [CTree.node.sizeOf_spec]
  omega

lemma list_map_attach {α β : Type*} (l : List α) (f : α → β) :
    l.attach.map (fun ⟨x, _⟩ => f x) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.attach_cons, ih]

lemma list_flatMap_attach {α β : Type*} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun ⟨x, _⟩ => f x) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_map]
    congr 1

lemma ncard_image_of_injOn' {α β : Type*} {s : Set α} {f : α → β}
    (hs : s.Finite) (hinj : Set.InjOn f s) : (f '' s).ncard = s.ncard := by
  classical
  have hfin_im : (f '' s).Finite := hs.image f
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card (f '' s) hfin_im]
  have heq : hfin_im.toFinset = hs.toFinset.image f := by
    ext y; simp
  rw [heq, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  exact hinj (hs.mem_toFinset.1 hx) (hs.mem_toFinset.1 hy) hxy

def CTree.labels : CTree → List ℕ
  | .node v cs => v :: cs.attach.flatMap (fun ⟨c, hc⟩ =>
      have := sizeOf_lt_node (v := v) hc
      c.labels)
termination_by t => sizeOf t

def CTree.leaves : CTree → List ℕ
  | .node v cs =>
    if cs.isEmpty then [v]
    else cs.attach.flatMap (fun ⟨c, hc⟩ =>
      have := sizeOf_lt_node (v := v) hc
      c.leaves)
termination_by t => sizeOf t

def CTree.isIncreasing : CTree → Prop
  | .node v cs => ∀ c, (hc : c ∈ cs) →
      have := sizeOf_lt_node (v := v) hc
      v < c.val ∧ c.isIncreasing
termination_by t => sizeOf t

def CTree.mapLabels (f : ℕ → ℕ) : CTree → CTree
  | .node v cs => .node (f v) (cs.attach.map (fun ⟨c, hc⟩ =>
      have := sizeOf_lt_node (v := v) hc
      c.mapLabels f))
termination_by t => sizeOf t

def CTree.shiftUp (t : CTree) : CTree := CTree.mapLabels (· + 1) t
def CTree.shiftDown (t : CTree) : CTree := CTree.mapLabels (· - 1) t

def CTree.isCallan (n : ℕ) (t : CTree) : Prop :=
  t.val = 0 ∧ t.labels.Perm (List.range (n + 1)) ∧ t.isIncreasing ∧ t.leaves.Pairwise (· < ·)

def pCatC : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => pCatC n k + (k + 1) * (Finset.Icc (k + 1) n).sum (fun j => pCatC n j)

lemma CTree.labels_node (v : ℕ) (cs : List CTree) :
    (CTree.node v cs).labels = v :: cs.flatMap CTree.labels := by
  rw [CTree.labels]
  congr 1
  exact list_flatMap_attach cs CTree.labels

lemma CTree.leaves_node_nil (v : ℕ) : (CTree.node v []).leaves = [v] := by
  rw [CTree.leaves]; simp

lemma CTree.leaves_node_cons (v : ℕ) (c : CTree) (cs : List CTree) :
    (CTree.node v (c :: cs)).leaves = (c :: cs).flatMap CTree.leaves := by
  rw [CTree.leaves]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  exact list_flatMap_attach (c :: cs) CTree.leaves

lemma CTree.isIncreasing_node (v : ℕ) (cs : List CTree) :
    (CTree.node v cs).isIncreasing ↔ ∀ c ∈ cs, v < c.val ∧ c.isIncreasing := by
  rw [CTree.isIncreasing]

lemma CTree.mapLabels_node (f : ℕ → ℕ) (v : ℕ) (cs : List CTree) :
    (CTree.node v cs).mapLabels f = .node (f v) (cs.map (CTree.mapLabels f)) := by
  rw [CTree.mapLabels]
  congr 1
  exact list_map_attach cs (CTree.mapLabels f)

lemma CTree.val_mem_labels (t : CTree) : t.val ∈ t.labels := by
  cases t with | node v cs => simp [CTree.val, CTree.labels_node]

lemma CTree.labels_nonempty (t : CTree) : t.labels ≠ [] := by
  cases t with | node v cs => simp [CTree.labels_node]

lemma CTree.leaves_nonempty (t : CTree) : t.leaves ≠ [] := by
  cases t with
  | node v cs =>
    cases cs with
    | nil => simp [CTree.leaves_node_nil]
    | cons c rest =>
      rw [CTree.leaves_node_cons]
      simp only [ne_eq, List.flatMap_eq_nil_iff, not_forall]
      have := sizeOf_lt_node (v := v) (c := c) (cs := c :: rest) List.mem_cons_self
      exact ⟨c, List.mem_cons_self, CTree.leaves_nonempty c⟩
termination_by sizeOf t

lemma CTree.mem_leaves_mem_labels (t : CTree) : ∀ x ∈ t.leaves, x ∈ t.labels := by
  cases t with
  | node v cs =>
    cases cs with
    | nil => intro x hx; simpa [CTree.leaves_node_nil, CTree.labels_node] using hx
    | cons c rest =>
      intro x hx
      rw [CTree.leaves_node_cons, List.mem_flatMap] at hx
      obtain ⟨ch, hch, hxch⟩ := hx
      rw [CTree.labels_node, List.mem_cons, List.mem_flatMap]
      have := sizeOf_lt_node (v := v) hch
      exact Or.inr ⟨ch, hch, CTree.mem_leaves_mem_labels ch x hxch⟩
termination_by sizeOf t

lemma CTree.isIncreasing_val_lt (t : CTree) (hinc : t.isIncreasing) :
    ∀ x ∈ t.labels, x = t.val ∨ t.val < x := by
  cases t with
  | node v cs =>
    intro x hx
    rw [CTree.labels_node, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · exact Or.inl rfl
    · rw [CTree.isIncreasing_node] at hinc
      obtain ⟨hlt, hinc_c⟩ := hinc c hc
      have := sizeOf_lt_node (v := v) hc
      rcases CTree.isIncreasing_val_lt c hinc_c x hxc with rfl | hlt2
      · exact Or.inr hlt
      · exact Or.inr (lt_trans hlt hlt2)
termination_by sizeOf t

lemma CTree.mapLabels_val (f : ℕ → ℕ) (t : CTree) : (t.mapLabels f).val = f t.val := by
  cases t with | node v cs => rw [CTree.mapLabels_node]; rfl

lemma CTree.mapLabels_labels (f : ℕ → ℕ) (t : CTree) :
    (t.mapLabels f).labels = t.labels.map f := by
  cases t with
  | node v cs =>
    rw [CTree.mapLabels_node, CTree.labels_node, CTree.labels_node, List.map_cons,
      List.flatMap_map, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro c hc
    have := sizeOf_lt_node (v := v) hc
    exact CTree.mapLabels_labels f c
termination_by sizeOf t

lemma CTree.mapLabels_leaves (f : ℕ → ℕ) (t : CTree) :
    (t.mapLabels f).leaves = t.leaves.map f := by
  cases t with
  | node v cs =>
    cases cs with
    | nil => rw [CTree.mapLabels_node, List.map_nil, CTree.leaves_node_nil, CTree.leaves_node_nil]; rfl
    | cons c rest =>
      rw [CTree.mapLabels_node, List.map_cons, CTree.leaves_node_cons, CTree.leaves_node_cons,
        List.flatMap_cons, List.flatMap_cons, List.map_append, List.flatMap_map, List.map_flatMap]
      congr 1
      · have := sizeOf_lt_node (v := v) (c := c) (cs := c :: rest) List.mem_cons_self
        exact CTree.mapLabels_leaves f c
      · apply List.flatMap_congr
        intro d hd
        have := sizeOf_lt_node (v := v) (List.mem_cons_of_mem c hd)
        exact CTree.mapLabels_leaves f d
termination_by sizeOf t

lemma CTree.mapLabels_comp (f g : ℕ → ℕ) (t : CTree) :
    (t.mapLabels g).mapLabels f = t.mapLabels (f ∘ g) := by
  cases t with
  | node v cs =>
    rw [CTree.mapLabels_node, CTree.mapLabels_node, CTree.mapLabels_node, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    have := sizeOf_lt_node (v := v) hc
    exact CTree.mapLabels_comp f g c
termination_by sizeOf t

lemma CTree.mapLabels_id (t : CTree) : t.mapLabels id = t := by
  cases t with
  | node v cs =>
    rw [CTree.mapLabels_node]
    congr 1
    conv_rhs => rw [← List.map_id cs]
    apply List.map_congr_left
    intro c hc
    have := sizeOf_lt_node (v := v) hc
    exact CTree.mapLabels_id c
termination_by sizeOf t

lemma CTree.mapLabels_congr {f g : ℕ → ℕ} (t : CTree) (h : ∀ x ∈ t.labels, f x = g x) :
    t.mapLabels f = t.mapLabels g := by
  cases t with
  | node v cs =>
    rw [CTree.mapLabels_node, CTree.mapLabels_node]
    congr 1
    · exact h v (by rw [CTree.labels_node]; exact List.mem_cons_self)
    · apply List.map_congr_left
      intro c hc
      have := sizeOf_lt_node (v := v) hc
      exact CTree.mapLabels_congr c (fun x hx => h x (by rw [CTree.labels_node]; exact List.mem_cons_of_mem v (List.mem_flatMap.2 ⟨c, hc, hx⟩)))
termination_by sizeOf t

lemma CTree.mapLabels_isIncreasing {f : ℕ → ℕ} (t : CTree)
    (hinc : t.isIncreasing) (hmono : ∀ x ∈ t.labels, ∀ y ∈ t.labels, x < y → f x < f y) :
    (t.mapLabels f).isIncreasing := by
  cases t with
  | node v cs =>
    rw [CTree.mapLabels_node, CTree.isIncreasing_node]
    rw [CTree.isIncreasing_node] at hinc
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    obtain ⟨hlt, hinc_c⟩ := hinc c hc
    have := sizeOf_lt_node (v := v) hc
    refine ⟨?_, ?_⟩
    · rw [CTree.mapLabels_val]
      exact hmono v (by rw [CTree.labels_node]; exact List.mem_cons_self)
        c.val (by rw [CTree.labels_node]; exact List.mem_cons_of_mem v (List.mem_flatMap.2 ⟨c, hc, c.val_mem_labels⟩)) hlt
    · exact CTree.mapLabels_isIncreasing c hinc_c
        (fun x hx y hy hxy => hmono x (by rw [CTree.labels_node]; exact List.mem_cons_of_mem v (List.mem_flatMap.2 ⟨c, hc, hx⟩))
          y (by rw [CTree.labels_node]; exact List.mem_cons_of_mem v (List.mem_flatMap.2 ⟨c, hc, hy⟩)) hxy)
termination_by sizeOf t

lemma CTree.shiftDown_shiftUp (t : CTree) : t.shiftUp.shiftDown = t := by
  unfold CTree.shiftUp CTree.shiftDown
  rw [CTree.mapLabels_comp]
  have : ((· - 1) ∘ (· + 1)) = id := by funext x; simp
  rw [this, CTree.mapLabels_id]

lemma CTree.shiftUp_shiftDown (t : CTree) (hpos : ∀ x ∈ t.labels, 1 ≤ x) :
    t.shiftDown.shiftUp = t := by
  unfold CTree.shiftUp CTree.shiftDown
  rw [CTree.mapLabels_comp]
  calc t.mapLabels ((· + 1) ∘ (· - 1)) = t.mapLabels id := by
        apply CTree.mapLabels_congr
        intro x hx
        have := hpos x hx
        simp; omega
    _ = t := CTree.mapLabels_id t

lemma pairwise_map_lt_of_mem {l : List ℕ} {f : ℕ → ℕ}
    (hp : l.Pairwise (· < ·)) (hmono : ∀ x ∈ l, ∀ y ∈ l, x < y → f x < f y) :
    (l.map f).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.pairwise_cons]
    rw [List.pairwise_cons] at hp
    refine ⟨?_, ih hp.2 (fun x hx y hy => hmono x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    exact hmono a List.mem_cons_self y (List.mem_cons_of_mem a hy) (hp.1 y hy)

lemma CTree.isCallan_zero_iff (t : CTree) : t.isCallan 0 ↔ t = .node 0 [] := by
  constructor
  · rintro ⟨hv, hperm, _, _⟩
    cases t with
    | node v cs =>
      simp only [CTree.val] at hv
      subst hv
      rw [CTree.labels_node] at hperm
      have hlen : (0 :: cs.flatMap CTree.labels).length = 1 := by simpa using hperm.length_eq
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hnil : cs = [] := by
        cases cs with
        | nil => rfl
        | cons c rest =>
          simp only [List.flatMap_cons, List.length_append] at hlen
          have : 0 < c.labels.length := List.length_pos_iff.2 c.labels_nonempty
          omega
      subst hnil; rfl
  · rintro rfl
    refine ⟨rfl, by simp [CTree.labels_node], ?_, ?_⟩
    · rw [CTree.isIncreasing_node]; intro c hc; cases hc
    · simp [CTree.leaves_node_nil]

lemma CTree.isCallan_deg_le (n : ℕ) (t : CTree) (ht : t.isCallan n) :
    t.children.length ≤ n := by
  cases t with
  | node v cs =>
    have hperm := ht.2.1
    rw [CTree.labels_node] at hperm
    have hlen : (v :: cs.flatMap CTree.labels).length = n + 1 := by simpa using hperm.length_eq
    have hsum : ∀ (l : List CTree), l.length ≤ (l.flatMap CTree.labels).length := by
      intro l; induction l with
      | nil => simp
      | cons c rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hpos : 1 ≤ c.labels.length := List.length_pos_iff.2 c.labels_nonempty
        omega
    have hsum_cs := hsum cs
    simp only [CTree.children, List.length_cons] at hlen ⊢
    omega

lemma CTree.isCallan_deg_pos (n : ℕ) (t : CTree) (ht : t.isCallan (n + 1)) :
    1 ≤ t.children.length := by
  cases t with
  | node v cs =>
    cases cs with
    | nil =>
      have hperm := ht.2.1
      rw [CTree.labels_node] at hperm
      have hlen := hperm.length_eq
      simp at hlen
    | cons c rest => simp [CTree.children]

lemma range_succ_eq_cons_map (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    simp

lemma CTree.exists_one_child {n : ℕ} {cs : List CTree}
    (ht : (CTree.node 0 cs).isCallan (n + 1)) :
    ∃ left sub right, cs = left ++ [CTree.node 1 sub] ++ right := by
  have h1mem : 1 ∈ (CTree.node 0 cs).labels := by
    rw [ht.2.1.mem_iff]; simp
  rw [CTree.labels_node, List.mem_cons, List.mem_flatMap] at h1mem
  rcases h1mem with h01 | ⟨c, hc, h1c⟩
  · omega
  · have hinc := (CTree.isIncreasing_node 0 cs).1 ht.2.2.1
    obtain ⟨h0lt, hinc_c⟩ := hinc c hc
    have hval1 : c.val = 1 := by
      rcases CTree.isIncreasing_val_lt c hinc_c 1 h1c with h | h
      · exact h.symm
      · omega
    obtain ⟨left, right, hcs⟩ := List.append_of_mem hc
    cases c with
    | node v sub =>
      simp only [CTree.val] at hval1
      subst hval1
      exact ⟨left, sub, right, by simpa using hcs⟩

lemma CTree.one_leaf_is_leftmost {n : ℕ} {left right : List CTree}
    (ht : (CTree.node 0 (left ++ [CTree.node 1 []] ++ right)).isCallan (n + 1)) :
    left = [] := by
  cases left with
  | nil => rfl
  | cons a rest =>
    exfalso
    have hleaves_pw : (CTree.node 0 (a :: (rest ++ [CTree.node 1 []] ++ right))).leaves.Pairwise (· < ·) := by
      simpa using ht.2.2.2
    rw [CTree.leaves_node_cons, List.flatMap_cons, List.flatMap_append, List.flatMap_append,
      List.flatMap_singleton, CTree.leaves_node_nil] at hleaves_pw
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a.leaves a.leaves_nonempty
    have h1_mem : 1 ∈ rest.flatMap CTree.leaves ++ [1] ++ right.flatMap CTree.leaves := by simp
    have hx_lt_1 : x < 1 := (List.pairwise_append.1 hleaves_pw).2.2 x hx 1 h1_mem
    have hx_mem : x ∈ a.labels := a.mem_leaves_mem_labels x hx
    have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1
    obtain ⟨h0a, hinc_a⟩ := hinc a (by simp)
    rcases CTree.isIncreasing_val_lt a hinc_a x hx_mem with rfl | hax <;> omega

def CTree.growLeaf (t : CTree) : CTree :=
  .node 0 (.node 1 [] :: t.children.map CTree.shiftUp)

def CTree.growInternal (i b : ℕ) (t : CTree) : CTree :=
  let cs := t.children.map CTree.shiftUp
  let left := cs.take i
  let mid := (cs.drop i).take b
  let right := cs.drop (i + b)
  .node 0 (left ++ [.node 1 mid] ++ right)

lemma CTree.growLeaf_isCallan {n : ℕ} {t : CTree} (ht : t.isCallan n) :
    t.growLeaf.isCallan (n + 1) := by
  cases t with
  | node v cs =>
    obtain ⟨hv, hperm, hinc, hleaves⟩ := ht
    simp only [CTree.val] at hv
    subst hv
    rw [CTree.isIncreasing_node] at hinc
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [CTree.labels_node, range_succ_eq_cons_map] at hperm
      have hcs_perm : (cs.flatMap CTree.labels).Perm ((List.range n).map (· + 1)) :=
        (List.perm_cons 0).1 hperm
      simp only [CTree.growLeaf, CTree.children]
      rw [CTree.labels_node, List.flatMap_cons, CTree.labels_node, List.flatMap_nil,
        List.singleton_append, range_succ_eq_cons_map (n + 1), range_succ_eq_cons_map n]
      simp only [List.map_cons, zero_add, List.perm_cons]
      have hmap : (cs.map CTree.shiftUp).flatMap CTree.labels =
          (cs.flatMap CTree.labels).map (· + 1) := by
        rw [List.flatMap_map, List.map_flatMap]
        apply List.flatMap_congr; intro c _; exact CTree.mapLabels_labels (· + 1) c
      rw [hmap]
      exact hcs_perm.map (· + 1)
    · simp only [CTree.growLeaf, CTree.children]
      rw [CTree.isIncreasing_node]
      intro d hd
      simp only [List.mem_cons, List.mem_map] at hd
      rcases hd with rfl | ⟨c, hc, rfl⟩
      · exact ⟨by simp [CTree.val], by rw [CTree.isIncreasing_node]; intro x hx; cases hx⟩
      · obtain ⟨h0c, hinc_c⟩ := hinc c hc
        refine ⟨by simp [CTree.shiftUp, CTree.mapLabels_val], ?_⟩
        exact CTree.mapLabels_isIncreasing c hinc_c (fun _ _ _ _ h => by omega)
    · cases cs with
      | nil =>
        simp only [CTree.growLeaf, CTree.children, List.map_nil]
        rw [CTree.leaves_node_cons, List.flatMap_singleton, CTree.leaves_node_nil]
        simp
      | cons c rest =>
        simp only [CTree.growLeaf, CTree.children, List.map_cons]
        rw [CTree.leaves_node_cons, List.flatMap_cons, CTree.leaves_node_nil, List.singleton_append,
          List.pairwise_cons]
        have hmap_leaves : ((c :: rest).map CTree.shiftUp).flatMap CTree.leaves =
            ((c :: rest).flatMap CTree.leaves).map (· + 1) := by
          rw [List.flatMap_map, List.map_flatMap]
          apply List.flatMap_congr; intro x _; exact CTree.mapLabels_leaves (· + 1) x
        have hflat : (c.shiftUp :: rest.map CTree.shiftUp).flatMap CTree.leaves =
            ((c :: rest).flatMap CTree.leaves).map (· + 1) := by
          simpa using hmap_leaves
        rw [hflat]
        constructor
        · intro x hx
          simp only [List.mem_map, List.mem_flatMap] at hx
          obtain ⟨y, ⟨d, hd, hy⟩, rfl⟩ := hx
          have hy_mem := d.mem_leaves_mem_labels y hy
          obtain ⟨h0d, hinc_d⟩ := hinc d hd
          rcases CTree.isIncreasing_val_lt d hinc_d y hy_mem with rfl | hdy <;> omega
        · rw [CTree.leaves_node_cons] at hleaves
          exact pairwise_map_lt_of_mem hleaves (fun _ _ _ _ h => by omega)

lemma CTree.growInternal_isCallan {n i b : ℕ} {t : CTree} (ht : t.isCallan n)
    (hb : 1 ≤ b) (hib : i + b ≤ t.children.length) :
    (t.growInternal i b).isCallan (n + 1) := by
  cases t with
  | node v cs =>
    obtain ⟨hv, hperm, hinc, hleaves⟩ := ht
    simp only [CTree.val] at hv
    subst hv
    rw [CTree.isIncreasing_node] at hinc
    simp only [CTree.children] at hib
    set cs' := cs.map CTree.shiftUp
    have hcs'_len : cs'.length = cs.length := List.length_map _
    have hsplit : cs' = cs'.take i ++ (cs'.drop i).take b ++ cs'.drop (i + b) := by
      have h1 := (List.take_append_drop i cs').symm
      have h2 := (List.take_append_drop b (cs'.drop i)).symm
      rw [List.drop_drop] at h2
      rw [List.append_assoc, ← h2, ← h1]
    have hmid_ne : (cs'.drop i).take b ≠ [] := by
      rw [← List.length_pos_iff, List.length_take, List.length_drop, hcs'_len]; omega
    have hshift_ok : ∀ c ∈ cs', 1 < c.val ∧ c.isIncreasing := by
      intro c hc
      simp only [cs', List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      obtain ⟨h0d, hinc_d⟩ := hinc d hd
      exact ⟨by rw [CTree.shiftUp, CTree.mapLabels_val]; omega,
        CTree.mapLabels_isIncreasing d hinc_d (fun _ _ _ _ h => by omega)⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [CTree.labels_node, range_succ_eq_cons_map] at hperm
      have hcs_perm : (cs.flatMap CTree.labels).Perm ((List.range n).map (· + 1)) :=
        (List.perm_cons 0).1 hperm
      have hcs'_flat : cs'.flatMap CTree.labels = (cs.flatMap CTree.labels).map (· + 1) := by
        simp only [cs', List.flatMap_map, List.map_flatMap]
        apply List.flatMap_congr; intro c _; exact CTree.mapLabels_labels (· + 1) c
      change (CTree.node 0 (cs'.take i ++ [CTree.node 1 ((cs'.drop i).take b)] ++ cs'.drop (i + b))).labels.Perm _
      rw [CTree.labels_node, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        CTree.labels_node, range_succ_eq_cons_map (n + 1), range_succ_eq_cons_map n]
      simp only [List.map_cons, zero_add, List.perm_cons]
      have hperm_mid :
          ((cs'.take i).flatMap CTree.labels ++ (1 :: ((cs'.drop i).take b).flatMap CTree.labels) ++
            (cs'.drop (i + b)).flatMap CTree.labels).Perm
          (1 :: ((cs'.take i).flatMap CTree.labels ++ ((cs'.drop i).take b).flatMap CTree.labels ++
            (cs'.drop (i + b)).flatMap CTree.labels)) := by
        rw [List.append_assoc]
        exact List.perm_middle.trans (List.Perm.cons 1 (by simp [List.append_assoc]))
      have hconcat : (cs'.take i).flatMap CTree.labels ++ ((cs'.drop i).take b).flatMap CTree.labels ++
          (cs'.drop (i + b)).flatMap CTree.labels = cs'.flatMap CTree.labels := by
        rw [← List.flatMap_append, ← List.flatMap_append, ← hsplit]
      rw [hconcat, hcs'_flat] at hperm_mid
      exact hperm_mid.trans (List.Perm.cons 1 (hcs_perm.map (· + 1)))
    · change (CTree.node 0 (cs'.take i ++ [CTree.node 1 ((cs'.drop i).take b)] ++ cs'.drop (i + b))).isIncreasing
      rw [CTree.isIncreasing_node]
      intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with (hd | rfl) | hd
      · have hcmem : d ∈ cs' := List.mem_of_mem_take hd
        obtain ⟨h1, h2⟩ := hshift_ok d hcmem
        exact ⟨by omega, h2⟩
      · refine ⟨by simp [CTree.val], ?_⟩
        rw [CTree.isIncreasing_node]
        intro c hc
        have hcmem : c ∈ cs' := List.mem_of_mem_drop (List.mem_of_mem_take hc)
        exact hshift_ok c hcmem
      · have hcmem : d ∈ cs' := List.mem_of_mem_drop hd
        obtain ⟨h1, h2⟩ := hshift_ok d hcmem
        exact ⟨by omega, h2⟩
    · have hcs_ne : cs ≠ [] := by intro hnil; rw [hnil] at hib; simp at hib; omega
      have hcs'_leaves : cs'.flatMap CTree.leaves = (cs.flatMap CTree.leaves).map (· + 1) := by
        simp only [cs', List.flatMap_map, List.map_flatMap]
        apply List.flatMap_congr; intro c _; exact CTree.mapLabels_leaves (· + 1) c
      have hnew_ne : cs'.take i ++ [CTree.node 1 ((cs'.drop i).take b)] ++ cs'.drop (i + b) ≠ [] := by simp
      have hleaves_eq : (CTree.node 0 (cs'.take i ++ [CTree.node 1 ((cs'.drop i).take b)] ++
          cs'.drop (i + b))).leaves = cs'.flatMap CTree.leaves := by
        cases h_eq : cs'.take i ++ [CTree.node 1 ((cs'.drop i).take b)] ++ cs'.drop (i + b) with
        | nil => exact absurd h_eq hnew_ne
        | cons x xs =>
          rw [CTree.leaves_node_cons, ← h_eq, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
          have h1l : (CTree.node 1 ((cs'.drop i).take b)).leaves =
              ((cs'.drop i).take b).flatMap CTree.leaves := by
            cases hm : (cs'.drop i).take b with
            | nil => exact absurd hm hmid_ne
            | cons y ys => exact CTree.leaves_node_cons 1 y ys
          rw [h1l, ← List.flatMap_append, ← List.flatMap_append, ← hsplit]
      change (CTree.node 0 (cs'.take i ++ [CTree.node 1 ((cs'.drop i).take b)] ++ cs'.drop (i + b))).leaves.Pairwise (· < ·)
      rw [hleaves_eq, hcs'_leaves]
      cases cs with
      | nil => exact absurd rfl hcs_ne
      | cons c rest =>
        rw [CTree.leaves_node_cons] at hleaves
        exact pairwise_map_lt_of_mem hleaves (fun _ _ _ _ h => by omega)

lemma CTree.growLeaf_deg (t : CTree) : t.growLeaf.children.length = t.children.length + 1 := by
  simp [CTree.growLeaf, CTree.children]

lemma CTree.growInternal_deg {i b : ℕ} (t : CTree) (hib : i + b ≤ t.children.length) :
    (t.growInternal i b).children.length = t.children.length - b + 1 := by
  cases t with | node v cs =>
  simp only [CTree.growInternal, CTree.children, List.length_append, List.length_singleton,
    List.length_take, List.length_drop, List.length_map] at hib ⊢
  omega

-- Injectivity and disjointness of growLeaf and growInternal
lemma CTree.growLeaf_injOn (n : ℕ) : Set.InjOn CTree.growLeaf {t | t.isCallan n} := by
  intro t₁ ht₁ t₂ ht₂ h
  cases t₁ with | node v₁ cs₁ =>
  cases t₂ with | node v₂ cs₂ =>
  have hv1 : v₁ = 0 := ht₁.1
  have hv2 : v₂ = 0 := ht₂.1
  subst hv1; subst hv2
  simp only [CTree.growLeaf, CTree.children, CTree.node.injEq, true_and, List.cons.injEq] at h
  have hmap := congrArg (List.map CTree.shiftDown) h
  simp only [List.map_map, Function.comp_def, CTree.shiftDown_shiftUp, List.map_id'] at hmap
  rw [hmap]

lemma CTree.growInternal_injOn (n i b : ℕ) :
    Set.InjOn (CTree.growInternal i b) {t | t.isCallan n ∧ i + b ≤ t.children.length} := by
  intro t₁ ⟨ht₁, hib₁⟩ t₂ ⟨ht₂, hib₂⟩ h
  cases t₁ with | node v₁ cs₁ =>
  cases t₂ with | node v₂ cs₂ =>
  have hv1 : v₁ = 0 := ht₁.1
  have hv2 : v₂ = 0 := ht₂.1
  subst hv1; subst hv2
  simp only [CTree.growInternal, CTree.children, CTree.node.injEq, true_and] at h
  set l₁ := cs₁.map CTree.shiftUp
  set l₂ := cs₂.map CTree.shiftUp
  simp only [CTree.children] at hib₁ hib₂
  have hlen1 : (l₁.take i).length = i := by simp [l₁]; omega
  have hlen2 : (l₂.take i).length = i := by simp [l₂]; omega
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hL, hR⟩ := List.append_inj h (by omega)
  simp only [List.cons_append, List.nil_append, List.cons.injEq, CTree.node.injEq, true_and] at hR
  obtain ⟨hM, hTail⟩ := hR
  have heq_l : l₁ = l₂ := by
    have hs1 : l₁ = l₁.take i ++ (l₁.drop i).take b ++ l₁.drop (i + b) := by
      have a := (List.take_append_drop i l₁).symm
      have b' := (List.take_append_drop b (l₁.drop i)).symm
      rw [List.drop_drop] at b'; rw [List.append_assoc, ← b', ← a]
    have hs2 : l₂ = l₂.take i ++ (l₂.drop i).take b ++ l₂.drop (i + b) := by
      have a := (List.take_append_drop i l₂).symm
      have b' := (List.take_append_drop b (l₂.drop i)).symm
      rw [List.drop_drop] at b'; rw [List.append_assoc, ← b', ← a]
    rw [hs1, hs2, hL, hM, hTail]
  have hmap := congrArg (List.map CTree.shiftDown) heq_l
  simp only [l₁, l₂, List.map_map, Function.comp_def, CTree.shiftDown_shiftUp, List.map_id'] at hmap
  rw [hmap]

def CallanSet (n k : ℕ) : Set CTree := {t | t.isCallan n ∧ t.children.length = k}

lemma CallanSet_zero_zero : CallanSet 0 0 = {CTree.node 0 []} := by
  ext t
  simp only [CallanSet, Set.mem_setOf_eq, Set.mem_singleton_iff, CTree.isCallan_zero_iff]
  exact ⟨And.left, fun h => ⟨h, by subst h; rfl⟩⟩

lemma CallanSet_zero_succ (k : ℕ) : CallanSet 0 (k + 1) = ∅ := by
  ext t
  simp only [CallanSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro ht; rw [CTree.isCallan_zero_iff] at ht; subst ht; simp [CTree.children]

lemma CallanSet_succ_zero (n : ℕ) : CallanSet (n + 1) 0 = ∅ := by
  ext t
  simp only [CallanSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro ht hdeg; have := CTree.isCallan_deg_pos n t ht; omega

-- Extract index and block length of node 1 in growInternal
lemma growInternal_params_unique {n k j₁ j₂ i₁ i₂ : ℕ} {t₁ t₂ : CTree}
    (ht₁ : t₁ ∈ CallanSet n j₁) (ht₂ : t₂ ∈ CallanSet n j₂)
    (hj₁ : k + 1 ≤ j₁) (hj₂ : k + 1 ≤ j₂)
    (hi₁ : i₁ < k + 1) (hi₂ : i₂ < k + 1)
    (heq : t₁.growInternal i₁ (j₁ - k) = t₂.growInternal i₂ (j₂ - k)) :
    j₁ = j₂ ∧ i₁ = i₂ := by
  -- Position of node 1 in children is uniquely i₁ = i₂, and its children length is j₁ - k = j₂ - k
  have h1_not_in : ∀ (t : CTree), t.isCallan n → ∀ c ∈ t.children.map CTree.shiftUp, c.val ≠ 1 := by
    intro t ht c hc
    rw [List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    cases t with | node v cs =>
    have hv := ht.1; subst hv
    have hinc := (CTree.isIncreasing_node 0 cs).1 ht.2.2.1 d hd
    rw [CTree.shiftUp, CTree.mapLabels_val]; omega
  simp only [CTree.growInternal, CTree.node.injEq, true_and] at heq
  set l₁ := t₁.children.map CTree.shiftUp
  set l₂ := t₂.children.map CTree.shiftUp
  have hlen1 : (l₁.take i₁).length = i₁ := by simp [l₁, ht₁.2]; omega
  have hlen2 : (l₂.take i₂).length = i₂ := by simp [l₂, ht₂.2]; omega
  have hno1 : ∀ c ∈ l₁.take i₁, c.val ≠ 1 := fun c hc => h1_not_in t₁ ht₁.1 c (List.mem_of_mem_take hc)
  have hno2 : ∀ c ∈ l₂.take i₂, c.val ≠ 1 := fun c hc => h1_not_in t₂ ht₂.1 c (List.mem_of_mem_take hc)
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[i₁]?) heq
      have hL : (l₁.take i₁ ++ [CTree.node 1 ((l₁.drop i₁).take (j₁ - k))] ++ l₁.drop (i₁ + (j₁ - k)))[i₁]? =
          some (CTree.node 1 ((l₁.drop i₁).take (j₁ - k))) := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]; simp
      have hR : (l₂.take i₂ ++ [CTree.node 1 ((l₂.drop i₂).take (j₂ - k))] ++ l₂.drop (i₂ + (j₂ - k)))[i₁]? =
          (l₂.take i₂)[i₁]? := by
        rw [List.append_assoc, List.getElem?_append_left (by omega)]
      rw [hL, hR] at hget
      have hmem : CTree.node 1 ((l₁.drop i₁).take (j₁ - k)) ∈ l₂.take i₂ :=
        List.mem_of_getElem? hget.symm
      exact hno2 _ hmem rfl
    · have hget := congrArg (fun l => l[i₂]?) heq
      have hR : (l₂.take i₂ ++ [CTree.node 1 ((l₂.drop i₂).take (j₂ - k))] ++ l₂.drop (i₂ + (j₂ - k)))[i₂]? =
          some (CTree.node 1 ((l₂.drop i₂).take (j₂ - k))) := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), hlen2, Nat.sub_self]; simp
      have hL : (l₁.take i₁ ++ [CTree.node 1 ((l₁.drop i₁).take (j₁ - k))] ++ l₁.drop (i₁ + (j₁ - k)))[i₂]? =
          (l₁.take i₁)[i₂]? := by
        rw [List.append_assoc, List.getElem?_append_left (by omega)]
      rw [hL, hR] at hget
      have hmem : CTree.node 1 ((l₂.drop i₂).take (j₂ - k)) ∈ l₁.take i₁ :=
        List.mem_of_getElem? hget
      exact hno1 _ hmem rfl
  subst hi_eq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨_, htail⟩ := List.append_inj heq (by omega)
  simp only [List.cons_append, List.nil_append, List.cons.injEq, CTree.node.injEq, true_and] at htail
  have hmlen := congrArg List.length htail.1
  simp only [List.length_take, List.length_drop, l₁, l₂, List.length_map, ht₁.2, ht₂.2] at hmlen
  omega


lemma growLeaf_ne_growInternal' {n k j i : ℕ} {t₁ t₂ : CTree}
    (ht₁ : t₁ ∈ CallanSet n k) (ht₂ : t₂ ∈ CallanSet n j) (hj : k + 1 ≤ j) (hi : i < k + 1) :
    t₁.growLeaf ≠ t₂.growInternal i (j - k) := by
  intro h
  simp only [CTree.growLeaf, CTree.growInternal, CTree.node.injEq, true_and] at h
  have hmem : CTree.node 1 ((t₂.children.map CTree.shiftUp |>.drop i).take (j - k)) ∈
      CTree.node 1 [] :: t₁.children.map CTree.shiftUp := by
    rw [h]; simp
  simp only [List.mem_cons, CTree.node.injEq, true_and, List.mem_map] at hmem
  rcases hmem with hnil | ⟨d, hd, hdeq⟩
  · have hlen := congrArg List.length hnil
    simp only [List.length_take, List.length_drop, List.length_map, ht₂.2, List.length_nil] at hlen
    have : min (j - k) (j - i) = j - k := Nat.min_eq_left (by omega)
    omega
  · cases t₁ with | node v cs =>
    have hv := ht₁.1.1; subst hv
    have h0d := ((CTree.isIncreasing_node 0 cs).1 ht₁.1.2.2.1 d hd).1
    have hval : (d.shiftUp).val = 1 := congrArg CTree.val hdeq
    rw [CTree.shiftUp, CTree.mapLabels_val] at hval
    omega

-- Complete decomposition of CallanSet (n+1) (k+1)
lemma CallanSet_succ_decomp (n k : ℕ) :
    CallanSet (n + 1) (k + 1) =
      CTree.growLeaf '' CallanSet n k ∪
      ⋃ j ∈ Finset.Icc (k + 1) n, ⋃ i ∈ Finset.range (k + 1),
        CTree.growInternal i (j - k) '' CallanSet n j := by
  ext t
  constructor
  · rintro ⟨ht, hdeg⟩
    cases t with
    | node v cs =>
      have hv : v = 0 := ht.1
      subst hv
      obtain ⟨left, sub, right, hcs⟩ := CTree.exists_one_child ht
      subst hcs
      have hnodup : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).labels.Nodup :=
        ht.2.1.nodup_iff.2 List.nodup_range
      cases sub with
      | nil =>
        have hleft : left = [] := CTree.one_leaf_is_leftmost ht
        subst hleft
        left
        have hr_pos : ∀ c ∈ right, ∀ x ∈ c.labels, 2 ≤ x := by
          intro c hc x hx
          have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1 c (by simp [hc])
          have hx_ne0 : x ≠ 0 := by
            rcases CTree.isIncreasing_val_lt c hinc.2 x hx with rfl | h <;> omega
          have hx_ne1 : x ≠ 1 := by
            intro h1; subst h1
            rw [CTree.labels_node, List.nil_append, List.cons_append, List.flatMap_cons,
              CTree.labels_node, List.flatMap_nil, List.singleton_append,
              List.nodup_cons, List.nodup_cons] at hnodup
            exact hnodup.2.1 (List.mem_flatMap.2 ⟨c, hc, hx⟩)
          omega
        refine ⟨CTree.node 0 (right.map CTree.shiftDown), ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
        · have hperm := ht.2.1
          rw [CTree.labels_node, List.nil_append, List.cons_append, List.flatMap_cons,
            CTree.labels_node, List.flatMap_nil, List.singleton_append,
            range_succ_eq_cons_map (n + 1), range_succ_eq_cons_map n] at hperm
          simp only [List.map_cons, zero_add, List.perm_cons] at hperm
          rw [CTree.labels_node, range_succ_eq_cons_map n, List.perm_cons]
          have hmap : (right.map CTree.shiftDown).flatMap CTree.labels =
              (right.flatMap CTree.labels).map (· - 1) := by
            rw [List.flatMap_map, List.map_flatMap]
            apply List.flatMap_congr; intro c _; exact CTree.mapLabels_labels (· - 1) c
          rw [hmap]
          have hsub := hperm.map (· - 1)
          simpa [List.map_map, Function.comp_def] using hsub
        · rw [CTree.isIncreasing_node]
          intro d hd
          rw [List.mem_map] at hd
          obtain ⟨c, hc, rfl⟩ := hd
          have hinc_c := ((CTree.isIncreasing_node 0 _).1 ht.2.2.1 c (by simp [hc])).2
          refine ⟨by rw [CTree.shiftDown, CTree.mapLabels_val]; have := hr_pos c hc c.val c.val_mem_labels; omega, ?_⟩
          exact CTree.mapLabels_isIncreasing c hinc_c (fun x hx y hy hxy => by
            have := hr_pos c hc x hx; have := hr_pos c hc y hy; omega)
        · cases right with
          | nil => simp [CTree.leaves_node_nil]
          | cons r rs =>
            have hleaves := ht.2.2.2
            simp only [List.nil_append, List.cons_append] at hleaves
            rw [CTree.leaves_node_cons, List.flatMap_cons, CTree.leaves_node_nil,
              List.singleton_append, List.pairwise_cons] at hleaves
            rw [List.map_cons, CTree.leaves_node_cons]
            have hmap_l : ((r :: rs).map CTree.shiftDown).flatMap CTree.leaves =
                ((r :: rs).flatMap CTree.leaves).map (· - 1) := by
              rw [List.flatMap_map, List.map_flatMap]
              apply List.flatMap_congr; intro c _; exact CTree.mapLabels_leaves (· - 1) c
            have hflat : (r.shiftDown :: rs.map CTree.shiftDown).flatMap CTree.leaves =
                ((r :: rs).flatMap CTree.leaves).map (· - 1) := by simpa using hmap_l
            rw [hflat]
            apply pairwise_map_lt_of_mem hleaves.2
            intro x hx y hy hxy
            rw [List.mem_flatMap] at hx hy
            obtain ⟨cx, hcx, hxl⟩ := hx
            obtain ⟨cy, hcy, hyl⟩ := hy
            have := hr_pos cx hcx x (cx.mem_leaves_mem_labels x hxl)
            have := hr_pos cy hcy y (cy.mem_leaves_mem_labels y hyl)
            omega
        · simp only [CTree.children, List.nil_append, List.cons_append, List.length_cons,
            Nat.add_right_cancel_iff] at hdeg
          simp [CTree.children, hdeg]
        · simp only [CTree.growLeaf, CTree.children, List.nil_append, List.cons_append, List.map_map]
          congr 2
          conv_rhs => rw [← List.map_id right]
          apply List.map_congr_left
          intro c hc
          exact CTree.shiftUp_shiftDown c (fun x hx => by have := hr_pos c hc x hx; omega)
      | cons s ss =>
        -- Internal case
        right
        set sub' := s :: ss
        set cs_red := left ++ sub' ++ right
        set j := cs_red.length
        set i := left.length
        have hdeg_eq : left.length + 1 + right.length = k + 1 := by
          simp only [CTree.children, List.length_append, List.length_singleton] at hdeg; omega
        have hi_lt : i < k + 1 := by omega
        have hj_ge : k + 1 ≤ j := by simp [j, cs_red, sub']; omega
        have h_all_pos : ∀ c ∈ cs_red, ∀ x ∈ c.labels, 2 ≤ x := by
          intro c hc x hx
          have hmem : c ∈ left ∨ c ∈ sub' ∨ c ∈ right := by simpa [cs_red, List.mem_append, or_assoc] using hc
          have hx_ge1 : 1 < x := by
            rcases hmem with hl | hm | hr
            · have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1 c (by simp [hl])
              have hx_ne0 : x ≠ 0 := by rcases CTree.isIncreasing_val_lt c hinc.2 x hx with rfl | h <;> omega
              have hx_ne1 : x ≠ 1 := by
                intro h1; subst h1
                rw [CTree.labels_node, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
                  CTree.labels_node, List.nodup_cons] at hnodup
                have hnd := List.nodup_append.1 hnodup.2
                have hnd2 := List.nodup_append.1 hnd.1
                exact hnd2.2.2 1 (List.mem_flatMap.2 ⟨c, hl, hx⟩) 1 (by simp) rfl
              omega
            · have hinc1 := ((CTree.isIncreasing_node 0 _).1 ht.2.2.1 (CTree.node 1 sub') (by simp)).2
              have hinc := (CTree.isIncreasing_node 1 sub').1 hinc1 c hm
              rcases CTree.isIncreasing_val_lt c hinc.2 x hx with rfl | h <;> omega
            · have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1 c (by simp [hr])
              have hx_ne0 : x ≠ 0 := by rcases CTree.isIncreasing_val_lt c hinc.2 x hx with rfl | h <;> omega
              have hx_ne1 : x ≠ 1 := by
                intro h1; subst h1
                rw [CTree.labels_node, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
                  CTree.labels_node, List.nodup_cons] at hnodup
                have hnd := List.nodup_append.1 hnodup.2
                exact hnd.2.2 1 (by simp) 1 (List.mem_flatMap.2 ⟨c, hr, hx⟩) rfl
              omega
          omega
        set t_red := CTree.node 0 (cs_red.map CTree.shiftDown)
        have ht_red_callan : t_red.isCallan n := by
          refine ⟨rfl, ?_, ?_, ?_⟩
          · have hperm := ht.2.1
            rw [CTree.labels_node, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
              CTree.labels_node, range_succ_eq_cons_map (n + 1), range_succ_eq_cons_map n] at hperm
            simp only [List.map_cons, zero_add, List.perm_cons] at hperm
            have hperm2 : (1 :: cs_red.flatMap CTree.labels).Perm (1 :: ((List.range n).map (· + 1)).map (· + 1)) := by
              have hmid : ((left.flatMap CTree.labels ++ (1 :: sub'.flatMap CTree.labels)) ++
                  right.flatMap CTree.labels).Perm (1 :: cs_red.flatMap CTree.labels) := by
                simp only [cs_red, List.flatMap_append]
                rw [List.append_assoc]
                exact List.perm_middle.trans (List.Perm.cons 1 (by simp [List.append_assoc]))
              exact hmid.symm.trans hperm
            rw [List.perm_cons] at hperm2
            rw [CTree.labels_node, range_succ_eq_cons_map n, List.perm_cons]
            have hmap : (cs_red.map CTree.shiftDown).flatMap CTree.labels =
                (cs_red.flatMap CTree.labels).map (· - 1) := by
              rw [List.flatMap_map, List.map_flatMap]
              apply List.flatMap_congr; intro c _; exact CTree.mapLabels_labels (· - 1) c
            rw [hmap]
            have hsub := hperm2.map (· - 1)
            simpa [List.map_map, Function.comp_def] using hsub
          · rw [CTree.isIncreasing_node]
            intro d hd
            rw [List.mem_map] at hd
            obtain ⟨c, hc, rfl⟩ := hd
            have hinc_c : c.isIncreasing := by
              have hmem : c ∈ left ∨ c ∈ sub' ∨ c ∈ right := by simpa [cs_red, List.mem_append, or_assoc] using hc
              rcases hmem with hl | hm | hr
              · exact ((CTree.isIncreasing_node 0 _).1 ht.2.2.1 c (by simp [hl])).2
              · have hinc1 := ((CTree.isIncreasing_node 0 _).1 ht.2.2.1 (CTree.node 1 sub') (by simp)).2
                exact ((CTree.isIncreasing_node 1 sub').1 hinc1 c hm).2
              · exact ((CTree.isIncreasing_node 0 _).1 ht.2.2.1 c (by simp [hr])).2
            refine ⟨by rw [CTree.shiftDown, CTree.mapLabels_val]; have := h_all_pos c hc c.val c.val_mem_labels; omega, ?_⟩
            exact CTree.mapLabels_isIncreasing c hinc_c (fun x hx y hy hxy => by
              have := h_all_pos c hc x hx; have := h_all_pos c hc y hy; omega)
          · have hleaves := ht.2.2.2
            have hcs_red_ne : cs_red ≠ [] := by simp [cs_red, sub']
            have hleaves_eq : (CTree.node 0 (left ++ [CTree.node 1 sub'] ++ right)).leaves =
                cs_red.flatMap CTree.leaves := by
              have hne : left ++ [CTree.node 1 sub'] ++ right ≠ [] := by simp
              cases h_eq : left ++ [CTree.node 1 sub'] ++ right with
              | nil => exact absurd h_eq hne
              | cons x xs =>
                rw [CTree.leaves_node_cons, ← h_eq, List.flatMap_append, List.flatMap_append,
                  List.flatMap_singleton, CTree.leaves_node_cons]
                simp [cs_red, sub', List.flatMap_append, List.flatMap_cons, List.append_assoc]
            rw [hleaves_eq] at hleaves
            have hmap_l : (cs_red.map CTree.shiftDown).flatMap CTree.leaves =
                (cs_red.flatMap CTree.leaves).map (· - 1) := by
              rw [List.flatMap_map, List.map_flatMap]
              apply List.flatMap_congr; intro c _; exact CTree.mapLabels_leaves (· - 1) c
            cases hcr : cs_red with
            | nil => exact absurd hcr hcs_red_ne
            | cons x xs =>
              simp only [t_red, hcr]
              rw [List.map_cons, CTree.leaves_node_cons]
              have hflat : (x.shiftDown :: xs.map CTree.shiftDown).flatMap CTree.leaves =
                  (cs_red.flatMap CTree.leaves).map (· - 1) := by simpa [hcr] using hmap_l
              rw [hflat]
              apply pairwise_map_lt_of_mem hleaves
              intro a ha b hb hab
              rw [List.mem_flatMap] at ha hb
              obtain ⟨ca, hca, hal⟩ := ha
              obtain ⟨cb, hcb, hbl⟩ := hb
              have := h_all_pos ca hca a (ca.mem_leaves_mem_labels a hal)
              have := h_all_pos cb hcb b (cb.mem_leaves_mem_labels b hbl)
              omega
        have hj_le : j ≤ n := by
          have := CTree.isCallan_deg_le n t_red ht_red_callan
          simpa [t_red, CTree.children, j] using this
        simp only [Set.mem_iUnion]
        refine ⟨j, Finset.mem_Icc.2 ⟨hj_ge, hj_le⟩, i, Finset.mem_range.2 hi_lt, t_red,
          ⟨ht_red_callan, by simp [t_red, CTree.children, j]⟩, ?_⟩
        -- growInternal i (j - k) t_red = t
        have hrec : t_red.children.map CTree.shiftUp = cs_red := by
          simp only [t_red, CTree.children, List.map_map]
          conv_rhs => rw [← List.map_id cs_red]
          apply List.map_congr_left
          intro c hc
          exact CTree.shiftUp_shiftDown c (fun x hx => by have := h_all_pos c hc x hx; omega)
        simp only [CTree.growInternal, hrec]
        have hjk : j - k = sub'.length := by simp [j, cs_red]; omega
        rw [hjk]
        have htake : cs_red.take i = left := by
          simp [cs_red, i, List.append_assoc]
        have hmid : (cs_red.drop i).take sub'.length = sub' := by
          simp [cs_red, i, List.append_assoc]
        have hdrop : cs_red.drop (i + sub'.length) = right := by
          have : i + sub'.length = (left ++ sub').length := by simp [i]
          rw [this]; simp [cs_red]
        rw [htake, hmid, hdrop]
  · rintro (⟨s, ⟨hs, hdeg⟩, rfl⟩ | hmem)
    · exact ⟨CTree.growLeaf_isCallan hs, by rw [CTree.growLeaf_deg, hdeg]⟩
    · simp only [Set.mem_iUnion] at hmem
      obtain ⟨j, hj, i, hi, s, ⟨hs, hdeg⟩, rfl⟩ := hmem
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range] at hi
      have hb : 1 ≤ j - k := by omega
      have hib : i + (j - k) ≤ s.children.length := by omega
      exact ⟨CTree.growInternal_isCallan hs hb hib, by rw [CTree.growInternal_deg s hib]; omega⟩

-- Finite + ncard = pCatC n k by induction on n!
lemma CallanSet_finite_and_ncard (n : ℕ) :
    ∀ k, (CallanSet n k).Finite ∧ (CallanSet n k).ncard = pCatC n k := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      rw [CallanSet_zero_zero]
      exact ⟨Set.finite_singleton _, by simp [pCatC]⟩
    | succ k =>
      rw [CallanSet_zero_succ]
      exact ⟨Set.finite_empty, by simp [pCatC]⟩
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      rw [CallanSet_succ_zero]
      exact ⟨Set.finite_empty, by simp [pCatC]⟩
    | succ k =>
      rw [CallanSet_succ_decomp]
      have hfin_leaf : (CTree.growLeaf '' CallanSet n k).Finite := (ih k).1.image _
      have hfin_int : ∀ j ∈ Finset.Icc (k + 1) n, ∀ i ∈ Finset.range (k + 1),
          (CTree.growInternal i (j - k) '' CallanSet n j).Finite :=
        fun j _ _ _ => (ih j).1.image _
      have hfin_big : (⋃ j ∈ Finset.Icc (k + 1) n, ⋃ i ∈ Finset.range (k + 1),
          CTree.growInternal i (j - k) '' CallanSet n j).Finite :=
        (Finset.Icc (k + 1) n).finite_toSet.biUnion fun j hj =>
          (Finset.range (k + 1)).finite_toSet.biUnion fun i hi => hfin_int j hj i hi
      refine ⟨hfin_leaf.union hfin_big, ?_⟩
      have hdisj_top : Disjoint (CTree.growLeaf '' CallanSet n k)
          (⋃ j ∈ Finset.Icc (k + 1) n, ⋃ i ∈ Finset.range (k + 1),
            CTree.growInternal i (j - k) '' CallanSet n j) := by
        rw [Set.disjoint_left]
        rintro x ⟨t₁, ht₁, rfl⟩ hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨j, hj, i, hi, t₂, ht₂, heq⟩ := hx
        exact growLeaf_ne_growInternal' ht₁ ht₂ (Finset.mem_Icc.1 hj).1 (Finset.mem_range.1 hi) heq.symm
      rw [Set.ncard_union_eq hdisj_top hfin_leaf hfin_big]
      have hnc_leaf : (CTree.growLeaf '' CallanSet n k).ncard = pCatC n k := by
        rw [ncard_image_of_injOn' (ih k).1 ((CTree.growLeaf_injOn n).mono (fun _ h => h.1)), (ih k).2]
      rw [hnc_leaf, pCatC]
      congr 1
      -- ncard of biUnion over Icc (k+1) n and range (k+1)
      have hbiUnion_ncard : ∀ (s : Finset ℕ) (f : ℕ → Set CTree),
          (∀ x ∈ s, (f x).Finite) →
          (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (f x) (f y)) →
          (⋃ x ∈ s, f x).ncard = s.sum (fun x => (f x).ncard) := by
        intro s f hfin hdisj
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha]
          have heq_u : (⋃ x ∈ insert a s, f x) = f a ∪ (⋃ x ∈ s, f x) := by
            ext z; simp [or_comm]
          rw [heq_u]
          have hfin_a := hfin a (Finset.mem_insert_self a s)
          have hfin_s : (⋃ x ∈ s, f x).Finite :=
            s.finite_toSet.biUnion fun x hx => hfin x (Finset.mem_insert_of_mem hx)
          have hd : Disjoint (f a) (⋃ x ∈ s, f x) := by
            rw [Set.disjoint_iUnion_right]; intro x
            rw [Set.disjoint_iUnion_right]; intro hx
            exact hdisj a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
          rw [Set.ncard_union_eq hd hfin_a hfin_s, ihs
            (fun x hx => hfin x (Finset.mem_insert_of_mem hx))
            (fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)]
      rw [hbiUnion_ncard (Finset.Icc (k + 1) n)
        (fun j => ⋃ i ∈ Finset.range (k + 1), CTree.growInternal i (j - k) '' CallanSet n j)
        (fun j hj => (Finset.range (k + 1)).finite_toSet.biUnion fun i hi => hfin_int j hj i hi)
        (fun j₁ hj₁ j₂ hj₂ hne => by
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          simp only [Set.mem_iUnion] at hx₁ hx₂
          obtain ⟨i₁, hi₁, t₁, ht₁, rfl⟩ := hx₁
          obtain ⟨i₂, hi₂, t₂, ht₂, heq⟩ := hx₂
          exact hne (growInternal_params_unique ht₁ ht₂ (Finset.mem_Icc.1 hj₁).1 (Finset.mem_Icc.1 hj₂).1
            (Finset.mem_range.1 hi₁) (Finset.mem_range.1 hi₂) heq.symm).1)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hbiUnion_ncard (Finset.range (k + 1))
        (fun i => CTree.growInternal i (j - k) '' CallanSet n j)
        (fun i hi => hfin_int j hj i hi)
        (fun i₁ hi₁ i₂ hi₂ hne => by
          rw [Set.disjoint_left]
          rintro x ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
          exact hne (growInternal_params_unique ht₁ ht₂ (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).1
            (Finset.mem_range.1 hi₁) (Finset.mem_range.1 hi₂) heq.symm).2)]
      have hconst : ∀ i ∈ Finset.range (k + 1),
          (CTree.growInternal i (j - k) '' CallanSet n j).ncard = pCatC n j := by
        intro i hi
        have h1 := (Finset.mem_Icc.1 hj).1
        have h2 := Finset.mem_range.1 hi
        have hsub : CallanSet n j ⊆ {t | t.isCallan n ∧ i + (j - k) ≤ t.children.length} :=
          fun t ht => ⟨ht.1, by rw [ht.2]; omega⟩
        rw [ncard_image_of_injOn' (ih j).1 ((CTree.growInternal_injOn n i (j - k)).mono hsub), (ih j).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma CallanTree_ncard (n : ℕ) :
    ({t : CTree | t.isCallan n}).Finite ∧
    ({t : CTree | t.isCallan n}).ncard = (Finset.range (n + 1)).sum (fun k => pCatC n k) := by
  have heq : {t : CTree | t.isCallan n} = ⋃ k ∈ Finset.range (n + 1), CallanSet n k := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, CallanSet, Finset.mem_range]
    constructor
    · intro ht
      exact ⟨t.children.length, Nat.lt_succ_of_le (CTree.isCallan_deg_le n t ht), ht, rfl⟩
    · rintro ⟨_, _, ht, _⟩; exact ht
  rw [heq]
  have hfin : (⋃ k ∈ Finset.range (n + 1), CallanSet n k).Finite :=
    (Finset.range (n + 1)).finite_toSet.biUnion fun k _ => (CallanSet_finite_and_ncard n k).1
  refine ⟨hfin, ?_⟩
  have hbiUnion : ∀ (s : Finset ℕ),
      (⋃ k ∈ s, CallanSet n k).ncard = s.sum (fun k => pCatC n k) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs =>
      rw [Finset.sum_insert ha]
      have heq_u : (⋃ k ∈ insert a s, CallanSet n k) = CallanSet n a ∪ (⋃ k ∈ s, CallanSet n k) := by
        ext z; simp [or_comm]
      rw [heq_u]
      have hd : Disjoint (CallanSet n a) (⋃ k ∈ s, CallanSet n k) := by
        rw [Set.disjoint_left]
        rintro t ⟨_, h1⟩ hx
        simp only [Set.mem_iUnion, CallanSet, Set.mem_setOf_eq] at hx
        obtain ⟨k, hk, _, h2⟩ := hx
        exact ha (by rw [← h1, h2]; exact hk)
      rw [Set.ncard_union_eq hd (CallanSet_finite_and_ncard n a).1
        (s.finite_toSet.biUnion fun k _ => (CallanSet_finite_and_ncard n k).1),
        (CallanSet_finite_and_ncard n a).2, ihs]
  exact hbiUnion (Finset.range (n + 1))

-- Piece D: Beaton-Britt bijection between Av(23-1-4) and Callan trees

def CTree.f (t : CTree) : ℕ := t.leaves.headD 0

def CTree.rmParent : CTree → ℕ
  | .node v cs =>
    match cs.attach.getLast? with
    | none => v
    | some ⟨c, hc⟩ =>
      if c.children.isEmpty then v
      else
        have := sizeOf_lt_node (v := v) hc
        c.rmParent
termination_by t => sizeOf t

def CTree.par (t : CTree) : ℕ := t.rmParent + 1
def CTree.g (t : CTree) : ℕ := min t.par (t.f + 1)

lemma CTree.rmParent_node_nil (v : ℕ) : (CTree.node v []).rmParent = v := by
  rw [CTree.rmParent]; simp

lemma CTree.rmParent_node_append (v : ℕ) (prefInit : List CTree) (c : CTree) :
    (CTree.node v (prefInit ++ [c])).rmParent = if c.children.isEmpty then v else c.rmParent := by
  rw [CTree.rmParent]
  have hne : (prefInit ++ [c]).attach ≠ [] := by simp
  have hgl : (prefInit ++ [c]).attach.getLast? = some ⟨c, by simp⟩ := by
    have h1 := List.getLast?_eq_some_getLast hne
    have h2 : ((prefInit ++ [c]).attach.getLast hne).1 = c := by
      have hmap : ((prefInit ++ [c]).attach.map Subtype.val).getLast? = some c := by
        simp
      rw [List.getLast?_map, h1] at hmap
      simpa using hmap
    rw [h1]; exact congrArg some (Subtype.ext h2)
  rw [hgl]

lemma CTree.rmParent_mem_labels (t : CTree) : t.rmParent ∈ t.labels := by
  cases t with
  | node v cs =>
    cases hcs : cs.reverse with
    | nil =>
      have hnil : cs = [] := List.reverse_eq_nil_iff.1 hcs
      subst hnil; rw [CTree.rmParent_node_nil]; exact CTree.val_mem_labels _
    | cons c restRev =>
      have hsplit : cs = restRev.reverse ++ [c] := by
        have := congrArg List.reverse hcs; simpa using this
      have hc_mem : c ∈ cs := by rw [hsplit]; simp
      have _ := sizeOf_lt_node (v := v) hc_mem
      have hm := CTree.rmParent_mem_labels c
      rw [hsplit, CTree.rmParent_node_append]
      split_ifs with hemp
      · exact CTree.val_mem_labels _
      · rw [CTree.labels_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, by simp, hm⟩)
termination_by sizeOf t

lemma CTree.mapLabels_rmParent (f : ℕ → ℕ) (t : CTree) :
    (t.mapLabels f).rmParent = f t.rmParent := by
  cases t with
  | node v cs =>
    cases hcs : cs.reverse with
    | nil =>
      have hnil : cs = [] := List.reverse_eq_nil_iff.1 hcs
      subst hnil; simp [CTree.mapLabels_node, CTree.rmParent_node_nil]
    | cons c restRev =>
      have hsplit : cs = restRev.reverse ++ [c] := by
        have := congrArg List.reverse hcs; simpa using this
      have hc_mem : c ∈ cs := by rw [hsplit]; simp
      have _ := sizeOf_lt_node (v := v) hc_mem
      have ih := CTree.mapLabels_rmParent f c
      rw [hsplit, CTree.mapLabels_node, List.map_append, List.map_singleton,
          CTree.rmParent_node_append, CTree.rmParent_node_append]
      have hemp : (c.mapLabels f).children.isEmpty = c.children.isEmpty := by
        cases c with | node cv ccs => simp [CTree.mapLabels_node, CTree.children]
      rw [hemp]
      split_ifs with h
      · rfl
      · exact ih
termination_by sizeOf t

lemma CTree.mapLabels_f (f : ℕ → ℕ) (t : CTree) : (t.mapLabels f).f = f t.f := by
  simp only [CTree.f, CTree.mapLabels_leaves]
  cases h : t.leaves with
  | nil => exact absurd h t.leaves_nonempty
  | cons a rest => simp

lemma CTree.f_mem_leaves (t : CTree) : t.f ∈ t.leaves := by
  simp only [CTree.f]
  cases h : t.leaves with
  | nil => exact absurd h t.leaves_nonempty
  | cons a rest => simp

lemma CTree.f_pos_of_isCallan {n : ℕ} {t : CTree} (ht : t.isCallan (n + 1)) : 1 ≤ t.f := by
  cases t with
  | node v cs =>
    have hv : v = 0 := ht.1; subst hv
    have hne : cs ≠ [] := by
      intro hnil; subst hnil
      have := ht.2.1.length_eq; simp [CTree.labels_node] at this
    cases cs with
    | nil => exact absurd rfl hne
    | cons c rest =>
      have hf := CTree.f_mem_leaves (.node 0 (c :: rest))
      rw [CTree.leaves_node_cons, List.mem_flatMap] at hf
      obtain ⟨c', hc', hfc'⟩ := hf
      have hinc := (CTree.isIncreasing_node 0 (c :: rest)).1 ht.2.2.1 c' hc'
      have hmem := c'.mem_leaves_mem_labels _ hfc'
      rcases CTree.isIncreasing_val_lt c' hinc.2 _ hmem with h | h <;> omega

lemma CTree.par_pos (t : CTree) : 1 ≤ t.par := by simp [CTree.par]

lemma CTree.max_label_mem_leaves (n : ℕ) : (u : CTree) → u.isIncreasing →
    (∀ x ∈ u.labels, x ≤ n) → n ∈ u.labels → n ∈ u.leaves
  | CTree.node v [], _, _, hn => by
      rw [CTree.labels_node, List.flatMap_nil] at hn
      simp only [List.mem_singleton] at hn; subst hn
      simp [CTree.leaves_node_nil]
  | CTree.node v (c :: rest), hinc, hle, hn => by
      rw [CTree.labels_node, List.mem_cons] at hn
      rcases hn with rfl | hn
      · exfalso
        have hc := (CTree.isIncreasing_node n (c :: rest)).1 hinc c List.mem_cons_self
        have := hle c.val (by rw [CTree.labels_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, List.mem_cons_self, c.val_mem_labels⟩))
        omega
      · rw [List.mem_flatMap] at hn
        obtain ⟨c', hc', hnc'⟩ := hn
        have := sizeOf_lt_node (v := v) hc'
        have hinc' := ((CTree.isIncreasing_node v (c :: rest)).1 hinc c' hc').2
        have hle' : ∀ x ∈ c'.labels, x ≤ n := fun x hx =>
          hle x (by rw [CTree.labels_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c', hc', hx⟩))
        rw [CTree.leaves_node_cons, List.mem_flatMap]
        exact ⟨c', hc', CTree.max_label_mem_leaves n c' hinc' hle' hnc'⟩
termination_by u => sizeOf u

lemma CTree.max_label_is_last_leaf {n : ℕ} {t : CTree} (ht : t.isCallan n) :
    t.leaves.getLast? = some n := by
  have hn_mem : n ∈ t.labels := by rw [ht.2.1.mem_iff]; simp
  have hle_n : ∀ x ∈ t.labels, x ≤ n := by
    intro x hx; rw [ht.2.1.mem_iff, List.mem_range] at hx; omega
  have hn_leaf : n ∈ t.leaves := CTree.max_label_mem_leaves n t ht.2.2.1 hle_n hn_mem
  have hne : t.leaves ≠ [] := t.leaves_nonempty
  obtain ⟨last, hlast⟩ : ∃ last, t.leaves.getLast? = some last :=
    Option.ne_none_iff_exists'.1 (by rw [ne_eq, List.getLast?_eq_none_iff]; exact hne)
  have hlast_le : last ≤ n := hle_n last (t.mem_leaves_mem_labels last (List.mem_of_getLast? hlast))
  have hn_le_last : n ≤ last := by
    have hpw := ht.2.2.2
    have haux : ∀ (l : List ℕ), l.Pairwise (· < ·) → l.getLast? = some last → ∀ x ∈ l, x ≤ last := by
      intro l; induction l with
      | nil => intro _ h; simp at h
      | cons a r ih =>
        cases r with
        | nil => intro _ h x hx; simp at h hx; subst h hx; exact le_rfl
        | cons b r' =>
          intro hp hl x hx
          rw [List.getLast?_cons_cons] at hl
          rw [List.pairwise_cons] at hp
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact le_of_lt (hp.1 last (List.mem_of_getLast? hl))
          · exact ih hp.2 hl x hx'
    exact haux t.leaves hpw hlast n hn_leaf
  have : last = n := by omega
  rwa [this] at hlast

lemma CTree.par_eq_one_iff {n : ℕ} {t : CTree} (ht : t.isCallan (n + 1)) :
    t.par = 1 ↔ ∃ segPref, t = .node 0 (segPref ++ [.node (n + 1) []]) := by
  cases t with
  | node v cs =>
    have hv : v = 0 := ht.1; subst hv
    have hne : cs ≠ [] := by
      intro hnil; subst hnil; have := ht.2.1.length_eq; simp [CTree.labels_node] at this
    have hsplit := List.dropLast_append_getLast hne
    set segPref := cs.dropLast
    set cLast := cs.getLast hne
    constructor
    · intro hpar
      have hrm : (CTree.node 0 cs).rmParent = 0 := by simp [CTree.par] at hpar; exact hpar
      rw [← hsplit, CTree.rmParent_node_append] at hrm
      split_ifs at hrm with hemp
      · cases hcLast : cLast with
        | node w ccs =>
          rw [hcLast] at hemp
          simp only [CTree.children, List.isEmpty_iff] at hemp
          subst hemp
          rw [hcLast] at hsplit
          have hlast := CTree.max_label_is_last_leaf ht
          have hlv : (CTree.node 0 (segPref ++ [CTree.node w []])).leaves =
              segPref.flatMap CTree.leaves ++ [w] := by
            cases segPref with
            | nil => simp [CTree.leaves_node_cons, CTree.leaves_node_nil]
            | cons a r =>
              rw [List.cons_append, CTree.leaves_node_cons, List.flatMap_cons, List.flatMap_append,
                  List.flatMap_singleton, CTree.leaves_node_nil, List.flatMap_cons, List.append_assoc]
          rw [← hsplit, hlv] at hlast
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            Option.some.injEq] at hlast
          rw [hlast] at hsplit
          exact ⟨segPref, by rw [← hsplit]⟩
      · exfalso
        have hinc := (CTree.isIncreasing_node 0 cs).1 ht.2.2.1 cLast (List.getLast_mem hne)
        have hm := cLast.rmParent_mem_labels
        rcases CTree.isIncreasing_val_lt cLast hinc.2 cLast.rmParent hm with h | h <;> omega
    · rintro ⟨segPref', heq⟩
      rw [heq, CTree.par, CTree.rmParent_node_append]
      simp [CTree.children]

lemma CTree.dropLast_isCallan_of_par_one {n : ℕ} {prefInit : List CTree}
    (ht : (CTree.node 0 (prefInit ++ [CTree.node (n + 1) []])).isCallan (n + 1)) :
    (CTree.node 0 prefInit).isCallan n := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have hperm := ht.2.1
    rw [CTree.labels_node, List.flatMap_append, List.flatMap_singleton, CTree.labels_node,
        List.flatMap_nil] at hperm
    rw [List.range_succ] at hperm
    have h1 : (0 :: (prefInit.flatMap CTree.labels ++ [n + 1])).Perm ((0 :: prefInit.flatMap CTree.labels) ++ [n + 1]) := by
      simp
    have h2 : ((0 :: prefInit.flatMap CTree.labels) ++ [n + 1]).Perm (List.range (n + 1) ++ [n + 1]) :=
      h1.symm.trans hperm
    rw [CTree.labels_node]
    exact (List.perm_append_right_iff [n + 1]).1 h2
  · rw [CTree.isIncreasing_node]
    intro c hc
    exact (CTree.isIncreasing_node 0 _).1 ht.2.2.1 c (List.mem_append_left _ hc)
  · cases prefInit with
    | nil => simp [CTree.leaves_node_nil]
    | cons a r =>
      have hpw := ht.2.2.2
      rw [List.cons_append, CTree.leaves_node_cons, List.flatMap_cons, List.flatMap_append,
          List.flatMap_singleton, CTree.leaves_node_nil, ← List.append_assoc] at hpw
      rw [CTree.leaves_node_cons, List.flatMap_cons]
      exact (List.pairwise_append.1 hpw).1

lemma CTree.growLeaf_f (t : CTree) : t.growLeaf.f = 1 := by
  simp [CTree.growLeaf, CTree.f, CTree.leaves_node_cons, CTree.leaves_node_nil]

lemma CTree.growInternal_leaves {i b : ℕ} (t : CTree) (hb : 1 ≤ b) (hib : i + b ≤ t.children.length) :
    (t.growInternal i b).leaves = t.leaves.map (· + 1) := by
  cases t with
  | node v cs =>
    simp only [CTree.children] at hib
    have hne : cs ≠ [] := by intro hnil; subst hnil; simp at hib; omega
    set cs' := cs.map CTree.shiftUp
    set left := cs'.take i
    set mid := (cs'.drop i).take b
    set right := cs'.drop (i + b)
    have hmid_ne : mid ≠ [] := by
      have : mid.length = b := by simp [mid, cs']; omega
      exact List.ne_nil_of_length_pos (by omega)
    have hmid_leaves : (CTree.node 1 mid).leaves = mid.flatMap CTree.leaves := by
      cases hmid : mid with
      | nil => exact absurd hmid hmid_ne
      | cons m mr => exact CTree.leaves_node_cons 1 m mr
    have hroot_leaves : (CTree.node 0 (left ++ [CTree.node 1 mid] ++ right)).leaves =
        (left ++ [CTree.node 1 mid] ++ right).flatMap CTree.leaves := by
      cases left with
      | nil => simp [CTree.leaves_node_cons]
      | cons a r => rw [List.cons_append, List.cons_append, CTree.leaves_node_cons]
    have hcs'_split : left ++ mid ++ right = cs' := by
      have h1 := List.take_append_drop i cs'
      have h2 := List.take_append_drop b (cs'.drop i)
      rw [List.drop_drop] at h2
      simp only [left, mid, right]; rw [List.append_assoc, h2, h1]
    change (CTree.node 0 (left ++ [CTree.node 1 mid] ++ right)).leaves = _
    rw [hroot_leaves, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, hmid_leaves,
        ← List.flatMap_append, ← List.flatMap_append, hcs'_split]
    have htl : (CTree.node v cs).leaves = cs.flatMap CTree.leaves := by
      cases cs with | nil => exact absurd rfl hne | cons a r => exact CTree.leaves_node_cons v a r
    rw [htl, List.map_flatMap]
    simp only [cs', List.flatMap_map]
    apply List.flatMap_congr
    intro c _; exact CTree.mapLabels_leaves (· + 1) c

lemma CTree.growInternal_f {i b : ℕ} (t : CTree) (hb : 1 ≤ b) (hib : i + b ≤ t.children.length) :
    (t.growInternal i b).f = t.f + 1 := by
  simp only [CTree.f, CTree.growInternal_leaves t hb hib]
  cases h : t.leaves with
  | nil => exact absurd h t.leaves_nonempty
  | cons a rest => simp

def findOneIdx (cs : List CTree) : ℕ :=
  cs.findIdx (fun c => decide (c.val = 1))

lemma findOneIdx_eq {left right : List CTree} {sub : List CTree}
    (hnot : ∀ c ∈ left, c.val ≠ 1) :
    findOneIdx (left ++ [CTree.node 1 sub] ++ right) = left.length := by
  induction left with
  | nil => simp [findOneIdx, CTree.val, List.findIdx_cons]
  | cons a r ih =>
    have ha : a.val ≠ 1 := hnot a List.mem_cons_self
    simp only [findOneIdx, List.cons_append, List.findIdx_cons, decide_eq_true_eq, ha,
      ↓reduceIte, List.length_cons]
    exact congrArg (· + 1) (ih (fun c hc => hnot c (List.mem_cons_of_mem _ hc)))

def bumpFromTwo (x : ℕ) : ℕ := if x ≤ 1 then x else x + 1
def unbumpFromTwo (x : ℕ) : ℕ := if x ≤ 1 then x else x - 1

lemma bumpFromTwo_strictMono : StrictMono bumpFromTwo := by
  intro a b hab
  simp only [bumpFromTwo]
  split_ifs <;> omega

lemma unbump_bump (x : ℕ) : unbumpFromTwo (bumpFromTwo x) = x := by
  simp only [unbumpFromTwo, bumpFromTwo]; split_ifs <;> omega

lemma bump_unbump {x : ℕ} (hx : x ≠ 2) : bumpFromTwo (unbumpFromTwo x) = x := by
  simp only [unbumpFromTwo, bumpFromTwo]; split_ifs <;> omega

def thetaCaseIII (thQ : CTree) : CTree :=
  let qpCs := CTree.node 2 [] :: thQ.children.map (CTree.mapLabels bumpFromTwo)
  let i := findOneIdx qpCs
  match qpCs[i - 1]?, qpCs[i]? with
  | some X, some (CTree.node 1 cs1) =>
    match cs1.reverse with
    | cLast :: cInitRev =>
      CTree.node 0 (qpCs.take (i - 1) ++ [CTree.node 1 (X :: cInitRev.reverse), cLast] ++ qpCs.drop (i + 1))
    | [] => CTree.node 0 qpCs
  | _, _ => CTree.node 0 qpCs

def thetaN : ℕ → CTree → CTree
  | 0, t => t
  | n + 1, t =>
    if t.par = 1 then
      (CTree.node 0 t.children.dropLast).growLeaf
    else
      let i := findOneIdx t.children
      match t.children[i]? with
      | some (CTree.node 1 []) =>
        let Q := CTree.node 0 (t.children.tail.map CTree.shiftDown)
        thetaCaseIII (thetaN n Q)
      | some (CTree.node 1 sub) =>
        let S := CTree.node 0 ((t.children.take i ++ sub ++ t.children.drop (i + 1)).map CTree.shiftDown)
        (thetaN n S).growInternal i sub.length
      | _ => t

lemma CTree.nodup_labels_of_isCallan {n : ℕ} {t : CTree} (ht : t.isCallan n) : t.labels.Nodup :=
  ht.2.1.nodup_iff.2 List.nodup_range

lemma CTree.one_child_not_in_left {n : ℕ} {left right sub : List CTree}
    (ht : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).isCallan (n + 1)) :
    (∀ c ∈ left, c.val ≠ 1) ∧ (∀ c ∈ right, c.val ≠ 1) := by
  have hnd := CTree.nodup_labels_of_isCallan ht
  rw [CTree.labels_node, List.nodup_cons] at hnd
  have hfl := hnd.2
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton] at hfl
  have h1 := List.nodup_append.1 hfl
  have h2 := List.nodup_append.1 h1.1
  constructor
  · intro c hc hv
    exact h2.2.2 1 (List.mem_flatMap.2 ⟨c, hc, by rw [← hv]; exact c.val_mem_labels⟩)
      1 (CTree.val_mem_labels (CTree.node 1 sub)) rfl
  · intro c hc hv
    exact h1.2.2 1 (List.mem_append_right _ (CTree.val_mem_labels (CTree.node 1 sub)))
      1 (List.mem_flatMap.2 ⟨c, hc, by rw [← hv]; exact c.val_mem_labels⟩) rfl

lemma CTree.contract_one_isCallan {n : ℕ} {left right sub : List CTree}
    (ht : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).isCallan (n + 1))
    (hsub : sub ≠ []) :
    let S := CTree.node 0 ((left ++ sub ++ right).map CTree.shiftDown)
    S.isCallan n ∧ S.growInternal left.length sub.length = CTree.node 0 (left ++ [CTree.node 1 sub] ++ right) := by
  intro S
  have hnd := CTree.nodup_labels_of_isCallan ht
  have hge2 : ∀ c ∈ left ++ sub ++ right, ∀ x ∈ c.labels, 2 ≤ x := by
    intro c hc x hx
    have hx_ge1 : 1 ≤ x := by
      have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · obtain ⟨h0c, hinc_c⟩ := hinc c (by simp [hc])
        rcases CTree.isIncreasing_val_lt c hinc_c x hx with rfl | h <;> omega
      · obtain ⟨_, hinc_1⟩ := hinc (CTree.node 1 sub) (by simp)
        obtain ⟨h1c, hinc_c⟩ := (CTree.isIncreasing_node 1 sub).1 hinc_1 c hc
        rcases CTree.isIncreasing_val_lt c hinc_c x hx with rfl | h <;> omega
      · obtain ⟨h0c, hinc_c⟩ := hinc c (by simp [hc])
        rcases CTree.isIncreasing_val_lt c hinc_c x hx with rfl | h <;> omega
    have hne1 : x ≠ 1 := by
      intro hxeq; subst hxeq
      rw [CTree.labels_node, List.nodup_cons] at hnd
      have hfl := hnd.2
      rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton, CTree.labels_node] at hfl
      have h1 := List.nodup_append.1 hfl
      have h2 := List.nodup_append.1 h1.1
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact h2.2.2 1 (List.mem_flatMap.2 ⟨c, hc, hx⟩) 1 List.mem_cons_self rfl
      · exact (List.nodup_cons.1 h2.2.1).1 (List.mem_flatMap.2 ⟨c, hc, hx⟩)
      · exact h1.2.2 1 (List.mem_append_right _ List.mem_cons_self) 1 (List.mem_flatMap.2 ⟨c, hc, hx⟩) rfl
    omega
  have hS_callan : S.isCallan n := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · have hperm := ht.2.1
      rw [CTree.labels_node, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
          CTree.labels_node, range_succ_eq_cons_map] at hperm
      have hcs_perm : ((left.flatMap CTree.labels ++ (1 :: sub.flatMap CTree.labels)) ++ right.flatMap CTree.labels).Perm
          ((List.range (n + 1)).map (· + 1)) := (List.perm_cons 0).1 hperm
      have hmid : (left.flatMap CTree.labels ++ (1 :: sub.flatMap CTree.labels) ++ right.flatMap CTree.labels).Perm
          (1 :: (left ++ sub ++ right).flatMap CTree.labels) := by
        simp only [List.flatMap_append, List.append_assoc, List.cons_append]
        exact List.perm_middle
      have h1 : (1 :: (left ++ sub ++ right).flatMap CTree.labels).Perm (1 :: (List.range n).map (· + 2)) := by
        have h2 := hmid.symm.trans hcs_perm
        rw [range_succ_eq_cons_map n, List.map_cons, List.map_map] at h2
        simpa [Function.comp_def] using h2
      have h2 : ((left ++ sub ++ right).flatMap CTree.labels).Perm ((List.range n).map (· + 2)) :=
        (List.perm_cons 1).1 h1
      rw [CTree.labels_node, range_succ_eq_cons_map n]
      apply List.Perm.cons 0
      have hflS : ((left ++ sub ++ right).map CTree.shiftDown).flatMap CTree.labels =
          ((left ++ sub ++ right).flatMap CTree.labels).map (· - 1) := by
        rw [List.flatMap_map, List.map_flatMap]
        apply List.flatMap_congr; intro c _; exact CTree.mapLabels_labels (· - 1) c
      rw [hflS]
      have h3 := h2.map (· - 1)
      rw [List.map_map] at h3
      have hfn : ((· - 1) ∘ (· + 2)) = (· + 1) := funext (fun x => by dsimp)
      rw [hfn] at h3; exact h3
    · rw [CTree.isIncreasing_node]
      intro c' hc'
      rw [List.mem_map] at hc'; obtain ⟨c, hc, rfl⟩ := hc'
      have hc2 := hge2 c hc
      have hinc_c : c.isIncreasing := by
        have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1
        simp only [List.mem_append] at hc
        rcases hc with (hc | hc) | hc
        · exact (hinc c (by simp [hc])).2
        · exact ((CTree.isIncreasing_node 1 sub).1 (hinc (CTree.node 1 sub) (by simp)).2 c hc).2
        · exact (hinc c (by simp [hc])).2
      refine ⟨by rw [CTree.shiftDown, CTree.mapLabels_val]; have := hc2 c.val c.val_mem_labels; omega, ?_⟩
      exact CTree.mapLabels_isIncreasing c hinc_c (fun a ha b hb hab => by have := hc2 a ha; have := hc2 b hb; omega)
    · have hleaves_t : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).leaves =
          (left ++ sub ++ right).flatMap CTree.leaves := by
        have h1 : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).leaves =
            (left ++ [CTree.node 1 sub] ++ right).flatMap CTree.leaves := by
          cases left with
          | nil => simp [CTree.leaves_node_cons]
          | cons a r => rw [List.cons_append, List.cons_append, CTree.leaves_node_cons]
        have h2 : (CTree.node 1 sub).leaves = sub.flatMap CTree.leaves := by
          cases sub with | nil => exact absurd rfl hsub | cons a r => exact CTree.leaves_node_cons 1 a r
        rw [h1, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, h2,
            ← List.flatMap_append, ← List.flatMap_append]
      have hpw_t : ((left ++ sub ++ right).flatMap CTree.leaves).Pairwise (· < ·) := by
        rw [← hleaves_t]; exact ht.2.2.2
      have hS_ne : (left ++ sub ++ right).map CTree.shiftDown ≠ [] := by
        intro hnil; simp only [List.map_eq_nil_iff, List.append_eq_nil_iff] at hnil
        exact hsub hnil.1.2
      have hleaves_S : S.leaves = ((left ++ sub ++ right).flatMap CTree.leaves).map (· - 1) := by
        have h1 : S.leaves = ((left ++ sub ++ right).map CTree.shiftDown).flatMap CTree.leaves := by
          cases h : (left ++ sub ++ right).map CTree.shiftDown with
          | nil => exact absurd h hS_ne
          | cons a r =>
            change (CTree.node 0 ((left ++ sub ++ right).map CTree.shiftDown)).leaves = _
            rw [h]; exact CTree.leaves_node_cons 0 a r
        rw [h1, List.flatMap_map, List.map_flatMap]
        apply List.flatMap_congr; intro c _; exact CTree.mapLabels_leaves (· - 1) c
      rw [hleaves_S]
      exact pairwise_map_lt_of_mem hpw_t (fun a ha b hb hab => by
        rw [List.mem_flatMap] at ha hb
        obtain ⟨ca, hca, hxa⟩ := ha; obtain ⟨cb, hcb, hxb⟩ := hb
        have := hge2 ca hca a (ca.mem_leaves_mem_labels a hxa)
        have := hge2 cb hcb b (cb.mem_leaves_mem_labels b hxb)
        omega)
  refine ⟨hS_callan, ?_⟩
  have hsh : ((left ++ sub ++ right).map CTree.shiftDown).map CTree.shiftUp = left ++ sub ++ right := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (left ++ sub ++ right)]
    apply List.map_congr_left
    intro c hc
    exact CTree.shiftUp_shiftDown c (fun x hx => by have := hge2 c hc x hx; omega)
  simp only [CTree.growInternal, S, CTree.children, hsh]
  congr 1
  have htk : (left ++ sub ++ right).take left.length = left := by
    rw [List.append_assoc]; exact List.take_left
  have hmid : ((left ++ sub ++ right).drop left.length).take sub.length = sub := by
    rw [List.append_assoc, List.drop_left]; exact List.take_left
  have hrt : (left ++ sub ++ right).drop (left.length + sub.length) = right := by
    have hlen : (left ++ sub).length = left.length + sub.length := List.length_append
    rw [← hlen]; exact List.drop_left
  rw [htk, hmid, hrt]

lemma CTree.delete_leaf_one_isCallan {n : ℕ} {rest : List CTree}
    (ht : (CTree.node 0 (CTree.node 1 [] :: rest)).isCallan (n + 1)) :
    let Q := CTree.node 0 (rest.map CTree.shiftDown)
    Q.isCallan n ∧ Q.growLeaf = CTree.node 0 (CTree.node 1 [] :: rest) := by
  intro Q
  have hnd := CTree.nodup_labels_of_isCallan ht
  have hge2 : ∀ c ∈ rest, ∀ x ∈ c.labels, 2 ≤ x := by
    intro c hc x hx
    have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1 c (List.mem_cons_of_mem _ hc)
    have hx1 : 1 ≤ x := by rcases CTree.isIncreasing_val_lt c hinc.2 x hx with rfl | h <;> omega
    have hne1 : x ≠ 1 := by
      intro hxeq; subst hxeq
      rw [CTree.labels_node, List.nodup_cons, List.flatMap_cons, CTree.labels_node, List.flatMap_nil] at hnd
      exact (List.nodup_cons.1 hnd.2).1 (List.mem_flatMap.2 ⟨c, hc, hx⟩)
    omega
  have hQ_callan : Q.isCallan n := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · have hperm := ht.2.1
      rw [CTree.labels_node, List.flatMap_cons, CTree.labels_node, List.flatMap_nil,
          range_succ_eq_cons_map] at hperm
      have h1 : (1 :: rest.flatMap CTree.labels).Perm (1 :: (List.range n).map (· + 2)) := by
        have h2 := (List.perm_cons 0).1 hperm
        rw [range_succ_eq_cons_map n, List.map_cons, List.map_map] at h2
        simpa [Function.comp_def] using h2
      have h2 := (List.perm_cons 1).1 h1
      rw [CTree.labels_node, range_succ_eq_cons_map n]
      apply List.Perm.cons 0
      have hflQ : (rest.map CTree.shiftDown).flatMap CTree.labels = (rest.flatMap CTree.labels).map (· - 1) := by
        rw [List.flatMap_map, List.map_flatMap]
        apply List.flatMap_congr; intro c _; exact CTree.mapLabels_labels (· - 1) c
      rw [hflQ]
      have h3 := h2.map (· - 1)
      rw [List.map_map] at h3
      have hfn : ((· - 1) ∘ (· + 2)) = (· + 1) := funext (fun x => by dsimp)
      rw [hfn] at h3; exact h3
    · rw [CTree.isIncreasing_node]
      intro c' hc'; rw [List.mem_map] at hc'; obtain ⟨c, hc, rfl⟩ := hc'
      have hc2 := hge2 c hc
      have hinc_c := ((CTree.isIncreasing_node 0 _).1 ht.2.2.1 c (List.mem_cons_of_mem _ hc)).2
      refine ⟨by rw [CTree.shiftDown, CTree.mapLabels_val]; have := hc2 c.val c.val_mem_labels; omega, ?_⟩
      exact CTree.mapLabels_isIncreasing c hinc_c (fun a ha b hb hab => by have := hc2 a ha; have := hc2 b hb; omega)
    · cases rest with
      | nil => simp [Q, CTree.leaves_node_nil]
      | cons a r =>
        have hpw := ht.2.2.2
        rw [CTree.leaves_node_cons, List.flatMap_cons, CTree.leaves_node_nil, List.singleton_append,
            List.pairwise_cons] at hpw
        have hleaves_Q : Q.leaves = ((a :: r).flatMap CTree.leaves).map (· - 1) := by
          simp only [Q, List.map_cons, CTree.leaves_node_cons, List.flatMap_cons, List.map_append]
          rw [CTree.shiftDown, CTree.mapLabels_leaves, List.flatMap_map, List.map_flatMap]
          congr 1; apply List.flatMap_congr; intro c _; exact CTree.mapLabels_leaves (· - 1) c
        rw [hleaves_Q]
        exact pairwise_map_lt_of_mem hpw.2 (fun x hx y hy hxy => by
          rw [List.mem_flatMap] at hx hy
          obtain ⟨cx, hcx, hxx⟩ := hx; obtain ⟨cy, hcy, hxy'⟩ := hy
          have := hge2 cx hcx x (cx.mem_leaves_mem_labels x hxx)
          have := hge2 cy hcy y (cy.mem_leaves_mem_labels y hxy')
          omega)
  refine ⟨hQ_callan, ?_⟩
  simp only [CTree.growLeaf, Q, CTree.children, List.map_map]
  congr 1; congr 1
  conv_rhs => rw [← List.map_id rest]
  apply List.map_congr_left
  intro c hc; exact CTree.shiftUp_shiftDown c (fun x hx => by have := hge2 c hc x hx; omega)

-- Properties of thetaCaseIII when thQ ∈ CallanTree (n + 1) and 2 ≤ thQ.f
lemma thetaCaseIII_props {n : ℕ} {thQ : CTree} (hq : thQ.isCallan (n + 1)) (hf : 2 ≤ thQ.f) :
    (thetaCaseIII thQ).isCallan (n + 2) ∧
    (thetaCaseIII thQ).children.length = thQ.children.length + 1 ∧
    (thetaCaseIII thQ).f = 2 ∧
    (∃ pref cs1 cLast suff, thetaCaseIII thQ = CTree.node 0 (pref ++ [CTree.node 1 cs1, cLast] ++ suff) ∧ cs1 ≠ []) := by
  cases thQ with
  | node v cs =>
    have hv : v = 0 := hq.1; subst hv
    obtain ⟨left, sub, right, rfl⟩ := CTree.exists_one_child hq
    have hsub_ne : sub ≠ [] := by
      intro hnil; subst hnil
      have hl : left = [] := CTree.one_leaf_is_leftmost hq
      subst hl
      have hf1 : (CTree.node 0 ([] ++ [CTree.node 1 []] ++ right)).f = 1 := by
        simp [CTree.f, CTree.leaves_node_cons, CTree.leaves_node_nil]
      omega
    have hnot_left := (CTree.one_child_not_in_left hq).1
    set bLeft := left.map (CTree.mapLabels bumpFromTwo)
    set bSub := sub.map (CTree.mapLabels bumpFromTwo)
    set bRight := right.map (CTree.mapLabels bumpFromTwo)
    have hbSub_ne : bSub ≠ [] := by simp [bSub, hsub_ne]
    set cLast := bSub.getLast hbSub_ne
    set cInit := bSub.dropLast
    have hbSub_split : bSub = cInit ++ [cLast] := (List.dropLast_append_getLast hbSub_ne).symm
    set qpCs := CTree.node 2 [] :: (bLeft ++ [CTree.node 1 bSub] ++ bRight)
    have hqpCs_eq : CTree.node 2 [] :: (left ++ [CTree.node 1 sub] ++ right).map (CTree.mapLabels bumpFromTwo) = qpCs := by
      simp [qpCs, bLeft, bSub, bRight, CTree.mapLabels_node, bumpFromTwo]
    set pref1 := CTree.node 2 [] :: bLeft
    have hqp_split : qpCs = pref1 ++ [CTree.node 1 bSub] ++ bRight := by simp [qpCs, pref1]
    have hnot_pref1 : ∀ c ∈ pref1, c.val ≠ 1 := by
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc'
      · simp [CTree.val]
      · simp only [bLeft, List.mem_map] at hc'; obtain ⟨c₀, hc₀, rfl⟩ := hc'
        rw [CTree.mapLabels_val]; have h1 := hnot_left c₀ hc₀
        have hpos := ((CTree.isIncreasing_node 0 _).1 hq.2.2.1 c₀ (by simp [hc₀])).1
        simp only [bumpFromTwo]; split_ifs <;> omega
    have hidx : findOneIdx qpCs = pref1.length := by rw [hqp_split]; exact findOneIdx_eq hnot_pref1
    have hpref1_ne : pref1 ≠ [] := List.cons_ne_nil _ _
    set X := pref1.getLast hpref1_ne
    set pref := pref1.dropLast
    have hpref1_split : pref1 = pref ++ [X] := (List.dropLast_append_getLast hpref1_ne).symm
    have hlen_p : pref1.length - 1 = pref.length := by simp [pref]
    have hres_eq : thetaCaseIII (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)) =
        CTree.node 0 (pref ++ [CTree.node 1 (X :: cInit), cLast] ++ bRight) := by
      simp only [thetaCaseIII, CTree.children, hqpCs_eq, hidx]
      have hget1 : qpCs[pref1.length - 1]? = some X := by
        rw [hlen_p, hqp_split, hpref1_split, List.append_assoc, List.append_assoc]
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; simp
      have hget2 : qpCs[pref1.length]? = some (CTree.node 1 bSub) := by
        rw [hqp_split, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; simp
      have hrev : bSub.reverse = cLast :: cInit.reverse := by
        rw [hbSub_split, List.reverse_append, List.reverse_singleton, List.singleton_append]
      simp only [hget1, hget2, hrev, List.reverse_reverse]
      have htk : qpCs.take (pref1.length - 1) = pref := by
        rw [hlen_p, hqp_split, hpref1_split, List.append_assoc, List.append_assoc]; exact List.take_left
      have hdp : qpCs.drop (pref1.length + 1) = bRight := by
        rw [hqp_split]
        have hlen : (pref1 ++ [CTree.node 1 bSub]).length = pref1.length + 1 := by simp
        rw [← hlen]; exact List.drop_left
      rw [htk, hdp]
    rw [hres_eq]
    have hX_ge2 : 2 ≤ X.val := by
      have hX_mem : X ∈ pref1 := List.getLast_mem hpref1_ne
      rcases List.mem_cons.1 hX_mem with h2 | hL
      · rw [h2]; simp [CTree.val]
      · simp only [bLeft, List.mem_map] at hL; obtain ⟨c₀, hc₀, hce⟩ := hL
        rw [← hce, CTree.mapLabels_val]
        have h1 := hnot_left c₀ hc₀
        have hpos := ((CTree.isIncreasing_node 0 _).1 hq.2.2.1 c₀ (by simp [hc₀])).1
        simp only [bumpFromTwo]; split_ifs <;> omega
    have hleaves_eq : (CTree.node 0 (pref ++ [CTree.node 1 (X :: cInit), cLast] ++ bRight)).leaves =
        2 :: (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).leaves.map bumpFromTwo := by
      have hroot : (CTree.node 0 (pref ++ [CTree.node 1 (X :: cInit), cLast] ++ bRight)).leaves =
          (pref ++ [CTree.node 1 (X :: cInit), cLast] ++ bRight).flatMap CTree.leaves := by
        cases pref with
        | nil => simp [CTree.leaves_node_cons]
        | cons a r => rw [List.cons_append, List.cons_append, CTree.leaves_node_cons]
      rw [hroot, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_singleton,
          CTree.leaves_node_cons, List.flatMap_cons, ← List.append_assoc, ← List.append_assoc]
      have h1 : pref.flatMap CTree.leaves ++ X.leaves = pref1.flatMap CTree.leaves := by
        conv_rhs => rw [hpref1_split, List.flatMap_append, List.flatMap_singleton]
      have h2 : cInit.flatMap CTree.leaves ++ cLast.leaves = bSub.flatMap CTree.leaves := by
        conv_rhs => rw [hbSub_split, List.flatMap_append, List.flatMap_singleton]
      rw [h1, List.append_assoc, List.append_assoc, ← List.append_assoc (cInit.flatMap CTree.leaves), h2]
      simp only [pref1, List.flatMap_cons, CTree.leaves_node_nil, List.singleton_append]
      have htl : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).leaves =
          (left ++ [CTree.node 1 sub] ++ right).flatMap CTree.leaves := by
        cases left with
        | nil => simp [CTree.leaves_node_cons]
        | cons a r => rw [List.cons_append, List.cons_append, CTree.leaves_node_cons]
      rw [htl, List.map_flatMap, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
      have hsub_l : (CTree.node 1 sub).leaves = sub.flatMap CTree.leaves := by
        cases sub with | nil => exact absurd rfl hsub_ne | cons a r => exact CTree.leaves_node_cons 1 a r
      rw [hsub_l, List.map_flatMap]
      simp only [bLeft, bSub, bRight, List.flatMap_map, List.append_assoc, List.cons_append]
      congr 1
      congr 1
      · apply List.flatMap_congr; intro c _; exact CTree.mapLabels_leaves bumpFromTwo c
      · congr 1
        · apply List.flatMap_congr; intro c _; exact CTree.mapLabels_leaves bumpFromTwo c
        · apply List.flatMap_congr; intro c _; exact CTree.mapLabels_leaves bumpFromTwo c
    refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, ⟨pref, X :: cInit, cLast, bRight, rfl, List.cons_ne_nil _ _⟩⟩
    · -- labels Perm range (n + 3)
      rw [CTree.labels_node, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
          List.flatMap_singleton, CTree.labels_node, List.flatMap_cons]
      have hfl_perm : (pref.flatMap CTree.labels ++ (1 :: (X.labels ++ cInit.flatMap CTree.labels) ++ cLast.labels) ++ bRight.flatMap CTree.labels).Perm
          (2 :: (bLeft.flatMap CTree.labels ++ (1 :: bSub.flatMap CTree.labels) ++ bRight.flatMap CTree.labels)) := by
        have h1 : pref.flatMap CTree.labels ++ X.labels = 2 :: bLeft.flatMap CTree.labels := by
          have := congrArg (List.flatMap CTree.labels) hpref1_split
          simp only [pref1, List.flatMap_cons, CTree.labels_node, List.flatMap_nil, List.singleton_append,
            List.flatMap_append, List.flatMap_singleton] at this
          simpa [List.append_nil] using this.symm
        have h2 : cInit.flatMap CTree.labels ++ cLast.labels = bSub.flatMap CTree.labels := by
          have := congrArg (List.flatMap CTree.labels) hbSub_split
          simpa [List.flatMap_append, List.flatMap_singleton] using this.symm
        have ha : (pref.flatMap CTree.labels ++ (1 :: (X.labels ++ cInit.flatMap CTree.labels) ++ cLast.labels) ++ bRight.flatMap CTree.labels).Perm
            (1 :: (pref.flatMap CTree.labels ++ X.labels) ++ (cInit.flatMap CTree.labels ++ cLast.labels) ++ bRight.flatMap CTree.labels) := by
          simp only [List.cons_append, List.append_assoc]
          exact List.perm_middle
        rw [h1, h2] at ha
        have hb : (1 :: (2 :: bLeft.flatMap CTree.labels) ++ bSub.flatMap CTree.labels ++ bRight.flatMap CTree.labels).Perm
            (2 :: (bLeft.flatMap CTree.labels ++ (1 :: bSub.flatMap CTree.labels) ++ bRight.flatMap CTree.labels)) := by
          simp only [List.cons_append, List.append_assoc]
          exact (List.Perm.swap 2 1 _).trans (List.Perm.cons 2 List.perm_middle.symm)
        exact ha.trans hb
      have hq_perm := hq.2.1
      rw [CTree.labels_node] at hq_perm
      have hmap_perm : ((left ++ [CTree.node 1 sub] ++ right).flatMap CTree.labels).map bumpFromTwo |>.Perm
          ((List.range (n + 2)).map bumpFromTwo).tail := by
        have h0 := hq_perm.map bumpFromTwo
        rw [List.map_cons, range_succ_eq_cons_map (n + 1), List.map_cons] at h0
        simp only [bumpFromTwo, Nat.zero_le, ↓reduceIte] at h0
        have h0' := (List.perm_cons 0).1 h0
        simpa [range_succ_eq_cons_map (n + 1), bumpFromTwo] using h0'
      have hb_eq : bLeft.flatMap CTree.labels ++ (1 :: bSub.flatMap CTree.labels) ++ bRight.flatMap CTree.labels =
          ((left ++ [CTree.node 1 sub] ++ right).flatMap CTree.labels).map bumpFromTwo := by
        simp only [bLeft, bSub, bRight, List.flatMap_append, List.flatMap_singleton, List.flatMap_map,
          List.map_append, List.map_flatMap, CTree.labels_node, List.map_cons, bumpFromTwo, le_refl, ↓reduceIte]
        congr 1
        · congr 1
          · apply List.flatMap_congr; intro c _; exact CTree.mapLabels_labels bumpFromTwo c
          · congr 1; apply List.flatMap_congr; intro c _; exact CTree.mapLabels_labels bumpFromTwo c
        · apply List.flatMap_congr; intro c _; exact CTree.mapLabels_labels bumpFromTwo c
      have hrange_bump : (0 :: 2 :: ((List.range (n + 2)).map bumpFromTwo).tail).Perm (List.range (n + 3)) := by
        have h1 : List.range (n + 3) = 0 :: 1 :: 2 :: (List.range n).map (· + 3) := by
          rw [range_succ_eq_cons_map (n + 2), range_succ_eq_cons_map (n + 1), range_succ_eq_cons_map n]
          simp [List.map_map, Function.comp_def]
        have h2 : ((List.range (n + 2)).map bumpFromTwo).tail = 1 :: (List.range n).map (· + 3) := by
          rw [range_succ_eq_cons_map (n + 1), range_succ_eq_cons_map n]
          simp only [List.map_cons, List.tail_cons, List.map_map, Function.comp_def, bumpFromTwo]
          simp only [le_refl, ↓reduceIte, List.cons.injEq, true_and]
          apply List.map_congr_left; intro x _; split_ifs <;> omega
        rw [h1, h2]
        exact List.Perm.cons 0 (List.Perm.swap 1 2 _)
      exact ((hfl_perm.trans (by rw [hb_eq]; exact hmap_perm.cons 2)).cons 0).trans hrange_bump
    · -- isIncreasing
      have hinc_q := (CTree.isIncreasing_node 0 _).1 hq.2.2.1
      have hinc_b : ∀ c ∈ bLeft ++ bSub ++ bRight, 0 < c.val ∧ c.isIncreasing := by
        intro c hc
        simp only [bLeft, bSub, bRight, List.mem_append, List.mem_map] at hc
        rcases hc with (⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩) | ⟨c₀, hc₀, rfl⟩
        · obtain ⟨h0, hi⟩ := hinc_q c₀ (by simp [hc₀])
          exact ⟨by rw [CTree.mapLabels_val]; simp only [bumpFromTwo]; split_ifs <;> omega,
            CTree.mapLabels_isIncreasing c₀ hi (fun a _ b _ hab => bumpFromTwo_strictMono hab)⟩
        · obtain ⟨h1, hi⟩ := (CTree.isIncreasing_node 1 sub).1 (hinc_q (CTree.node 1 sub) (by simp)).2 c₀ hc₀
          exact ⟨by rw [CTree.mapLabels_val]; simp only [bumpFromTwo]; split_ifs <;> omega,
            CTree.mapLabels_isIncreasing c₀ hi (fun a _ b _ hab => bumpFromTwo_strictMono hab)⟩
        · obtain ⟨h0, hi⟩ := hinc_q c₀ (by simp [hc₀])
          exact ⟨by rw [CTree.mapLabels_val]; simp only [bumpFromTwo]; split_ifs <;> omega,
            CTree.mapLabels_isIncreasing c₀ hi (fun a _ b _ hab => bumpFromTwo_strictMono hab)⟩
      have hinc_pref1 : ∀ c ∈ pref1, 0 < c.val ∧ c.isIncreasing := by
        intro c hc; rcases List.mem_cons.1 hc with rfl | hc'
        · exact ⟨by simp [CTree.val], by rw [CTree.isIncreasing_node]; simp⟩
        · exact hinc_b c (by simp [hc'])
      rw [CTree.isIncreasing_node]
      intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (hc | rfl | rfl) | hc
      · exact hinc_pref1 c (by rw [hpref1_split]; exact List.mem_append_left _ hc)
      · refine ⟨by simp [CTree.val], ?_⟩
        rw [CTree.isIncreasing_node]
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd'
        · exact ⟨by omega, (hinc_pref1 X (List.getLast_mem hpref1_ne)).2⟩
        · have hd_mem : d ∈ bSub := by rw [hbSub_split]; exact List.mem_append_left _ hd'
          simp only [bSub, List.mem_map] at hd_mem; obtain ⟨d₀, hd₀, rfl⟩ := hd_mem
          obtain ⟨h1d, hid⟩ := (CTree.isIncreasing_node 1 sub).1 (hinc_q (CTree.node 1 sub) (by simp)).2 d₀ hd₀
          exact ⟨by rw [CTree.mapLabels_val]; simp only [bumpFromTwo]; split_ifs <;> omega,
            CTree.mapLabels_isIncreasing d₀ hid (fun a _ b _ hab => bumpFromTwo_strictMono hab)⟩
      · exact hinc_b cLast (by simp [cLast, List.getLast_mem hbSub_ne])
      · exact hinc_b c (by simp [hc])
    · -- leaves Pairwise (<)
      rw [hleaves_eq, List.pairwise_cons]
      refine ⟨?_, pairwise_map_lt_of_mem hq.2.2.2 (fun a _ b _ hab => bumpFromTwo_strictMono hab)⟩
      intro y hy
      rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
      have hx_ge : 2 ≤ x := by
        have hpw := hq.2.2.2
        cases hlv : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).leaves with
        | nil => exact absurd hlv (CTree.leaves_nonempty _)
        | cons hd tl =>
          have hhd : hd = (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).f := by simp only [CTree.f, hlv]; rfl
          rw [hlv] at hx hpw
          rcases List.mem_cons.1 hx with rfl | hx'
          · omega
          · have := (List.pairwise_cons.1 hpw).1 x hx'; omega
      simp only [bumpFromTwo]; split_ifs <;> omega
    · -- deg
      simp only [CTree.children, List.length_append, List.length_cons, List.length_nil]
      have h1 : pref.length + 1 = pref1.length := by simp [pref, pref1]
      have h2 : pref1.length = left.length + 1 := by simp [pref1, bLeft]
      have h3 : bRight.length = right.length := by simp [bRight]
      omega
    · simp only [CTree.f, hleaves_eq]; rfl


-- Injectivity of thetaCaseIII on {thQ | thQ.isCallan (n + 1) ∧ 2 ≤ thQ.f}
lemma thetaCaseIII_injOn (n : ℕ) :
    Set.InjOn thetaCaseIII {t : CTree | t.isCallan (n + 1) ∧ 2 ≤ t.f} := by
  intro t₁ ⟨ht₁, hf₁⟩ t₂ ⟨ht₂, hf₂⟩ heq
  cases t₁ with | node v₁ cs₁ =>
  cases t₂ with | node v₂ cs₂ =>
  have hv₁ : v₁ = 0 := ht₁.1; subst hv₁
  have hv₂ : v₂ = 0 := ht₂.1; subst hv₂
  obtain ⟨l₁, s₁, r₁, rfl⟩ := CTree.exists_one_child ht₁
  obtain ⟨l₂, s₂, r₂, rfl⟩ := CTree.exists_one_child ht₂
  have hs₁_ne : s₁ ≠ [] := by
    intro hnil; subst hnil; have hl := CTree.one_leaf_is_leftmost ht₁; subst hl
    have : (CTree.node 0 ([] ++ [CTree.node 1 []] ++ r₁)).f = 1 := by
      simp [CTree.f, CTree.leaves_node_cons, CTree.leaves_node_nil]
    omega
  have hs₂_ne : s₂ ≠ [] := by
    intro hnil; subst hnil; have hl := CTree.one_leaf_is_leftmost ht₂; subst hl
    have : (CTree.node 0 ([] ++ [CTree.node 1 []] ++ r₂)).f = 1 := by
      simp [CTree.f, CTree.leaves_node_cons, CTree.leaves_node_nil]
    omega
  -- Unfold thetaCaseIII on both sides
  have hunf : ∀ {l s r : List CTree},
      (CTree.node 0 (l ++ [CTree.node 1 s] ++ r)).isCallan (n + 1) → (hsne : s ≠ []) →
      let bL := l.map (CTree.mapLabels bumpFromTwo)
      let bS := s.map (CTree.mapLabels bumpFromTwo)
      let bR := r.map (CTree.mapLabels bumpFromTwo)
      let p1 := CTree.node 2 [] :: bL
      let X := p1.getLast (List.cons_ne_nil _ _)
      let cL := bS.getLast (by simp [bS, hsne])
      thetaCaseIII (CTree.node 0 (l ++ [CTree.node 1 s] ++ r)) =
        CTree.node 0 (p1.dropLast ++ [CTree.node 1 (X :: bS.dropLast), cL] ++ bR) := by
    intro l s r hq hsne
    dsimp only
    set bL := l.map (CTree.mapLabels bumpFromTwo)
    set bS := s.map (CTree.mapLabels bumpFromTwo)
    set bR := r.map (CTree.mapLabels bumpFromTwo)
    set p1 := CTree.node 2 [] :: bL
    have hbS_ne : bS ≠ [] := by simp [bS, hsne]
    set cL := bS.getLast hbS_ne
    set cI := bS.dropLast
    set X := p1.getLast (List.cons_ne_nil _ _)
    set pf := p1.dropLast
    have hnot_l := (CTree.one_child_not_in_left hq).1
    have hnot_p1 : ∀ c ∈ p1, c.val ≠ 1 := by
      intro c hc; rcases List.mem_cons.1 hc with rfl | hc'
      · simp [CTree.val]
      · simp only [bL, List.mem_map] at hc'; obtain ⟨c₀, hc₀, rfl⟩ := hc'
        rw [CTree.mapLabels_val]; have := hnot_l c₀ hc₀
        have := ((CTree.isIncreasing_node 0 _).1 hq.2.2.1 c₀ (by simp [hc₀])).1
        simp only [bumpFromTwo]; split_ifs <;> omega
    set qpCs := CTree.node 2 [] :: (bL ++ [CTree.node 1 bS] ++ bR)
    have hqp_eq : CTree.node 2 [] :: (l ++ [CTree.node 1 s] ++ r).map (CTree.mapLabels bumpFromTwo) = qpCs := by
      simp [qpCs, bL, bS, bR, CTree.mapLabels_node, bumpFromTwo]
    have hqp_sp : qpCs = p1 ++ [CTree.node 1 bS] ++ bR := by simp [qpCs, p1]
    have hidx : findOneIdx qpCs = p1.length := by rw [hqp_sp]; exact findOneIdx_eq hnot_p1
    have hp1_sp : p1 = pf ++ [X] := (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
    have hbS_sp : bS = cI ++ [cL] := (List.dropLast_append_getLast hbS_ne).symm
    have hlp : p1.length - 1 = pf.length := by simp [pf]
    simp only [thetaCaseIII, CTree.children, hqp_eq, hidx]
    have hget1 : qpCs[p1.length - 1]? = some X := by
      rw [hlp, hqp_sp, hp1_sp, List.append_assoc, List.append_assoc,
          List.getElem?_append_right (le_refl _), Nat.sub_self]; simp
    have hget2 : qpCs[p1.length]? = some (CTree.node 1 bS) := by
      rw [hqp_sp, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; simp
    have hrev : bS.reverse = cL :: cI.reverse := by
      rw [hbS_sp, List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [hget1, hget2, hrev, List.reverse_reverse]
    have htk : qpCs.take (p1.length - 1) = pf := by
      rw [hlp, hqp_sp, hp1_sp, List.append_assoc, List.append_assoc]; exact List.take_left
    have hdp : qpCs.drop (p1.length + 1) = bR := by
      rw [hqp_sp]; have hlen : (p1 ++ [CTree.node 1 bS]).length = p1.length + 1 := by simp
      rw [← hlen]; exact List.drop_left
    rw [htk, hdp]
  rw [hunf ht₁ hs₁_ne, hunf ht₂ hs₂_ne] at heq
  -- Both sides are Callan trees with unique child having val = 1!
  have hcallan₁ := (thetaCaseIII_props ht₁ hf₁).1
  rw [hunf ht₁ hs₁_ne] at hcallan₁
  have hcallan₂ := (thetaCaseIII_props ht₂ hf₂).1
  rw [hunf ht₂ hs₂_ne] at hcallan₂
  set bL₁ := l₁.map (CTree.mapLabels bumpFromTwo)
  set bS₁ := s₁.map (CTree.mapLabels bumpFromTwo)
  set bR₁ := r₁.map (CTree.mapLabels bumpFromTwo)
  set p₁ := CTree.node 2 [] :: bL₁
  set bL₂ := l₂.map (CTree.mapLabels bumpFromTwo)
  set bS₂ := s₂.map (CTree.mapLabels bumpFromTwo)
  set bR₂ := r₂.map (CTree.mapLabels bumpFromTwo)
  set p₂ := CTree.node 2 [] :: bL₂
  have hcs_eq : p₁.dropLast ++ [CTree.node 1 (p₁.getLast (List.cons_ne_nil _ _) :: bS₁.dropLast), bS₁.getLast (by simp [bS₁, hs₁_ne])] ++ bR₁ =
      p₂.dropLast ++ [CTree.node 1 (p₂.getLast (List.cons_ne_nil _ _) :: bS₂.dropLast), bS₂.getLast (by simp [bS₂, hs₂_ne])] ++ bR₂ := by
    exact (CTree.node.inj heq).2
  have hnot₁ : ∀ c ∈ p₁.dropLast, c.val ≠ 1 :=
    (CTree.one_child_not_in_left (by simpa [List.append_assoc] using hcallan₁)).1
  have hnot₂ : ∀ c ∈ p₂.dropLast, c.val ≠ 1 :=
    (CTree.one_child_not_in_left (by simpa [List.append_assoc] using hcallan₂)).1
  have hidx_eq : p₁.dropLast.length = p₂.dropLast.length := by
    have h1 := congrArg findOneIdx hcs_eq
    have hf1 : findOneIdx (p₁.dropLast ++ [CTree.node 1 (p₁.getLast (List.cons_ne_nil _ _) :: bS₁.dropLast)] ++ (bS₁.getLast (by simp [bS₁, hs₁_ne]) :: bR₁)) = p₁.dropLast.length :=
      findOneIdx_eq hnot₁
    have hf2 : findOneIdx (p₂.dropLast ++ [CTree.node 1 (p₂.getLast (List.cons_ne_nil _ _) :: bS₂.dropLast)] ++ (bS₂.getLast (by simp [bS₂, hs₂_ne]) :: bR₂)) = p₂.dropLast.length :=
      findOneIdx_eq hnot₂
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1
    have hf1' : findOneIdx (p₁.dropLast ++ CTree.node 1 (p₁.getLast (List.cons_ne_nil _ _) :: bS₁.dropLast) :: bS₁.getLast (by simp [bS₁, hs₁_ne]) :: bR₁) = p₁.dropLast.length := by simpa [List.append_assoc] using hf1
    have hf2' : findOneIdx (p₂.dropLast ++ CTree.node 1 (p₂.getLast (List.cons_ne_nil _ _) :: bS₂.dropLast) :: bS₂.getLast (by simp [bS₂, hs₂_ne]) :: bR₂) = p₂.dropLast.length := by simpa [List.append_assoc] using hf2
    rwa [hf1', hf2'] at h1
  have hdl_eq := List.append_inj_left (by simpa [List.append_assoc] using hcs_eq) hidx_eq
  have hrest_eq := List.append_inj_right (by simpa [List.append_assoc] using hcs_eq) hidx_eq
  simp only [List.cons.injEq, CTree.node.injEq, true_and] at hrest_eq
  obtain ⟨⟨hX_eq, hSdl_eq⟩, hSL_eq, hbR_eq⟩ := hrest_eq
  have hp_eq : p₁ = p₂ := by
    have h1 := List.dropLast_append_getLast (l := p₁) (List.cons_ne_nil _ _)
    have h2 := List.dropLast_append_getLast (l := p₂) (List.cons_ne_nil _ _)
    rw [← h1, ← h2, hdl_eq, hX_eq]
  have hbL_eq : bL₁ = bL₂ := (List.cons.inj hp_eq).2
  have hbS_eq : bS₁ = bS₂ := by
    rw [← List.dropLast_append_getLast (by simp [bS₁, hs₁_ne] : bS₁ ≠ []),
        ← List.dropLast_append_getLast (by simp [bS₂, hs₂_ne] : bS₂ ≠ []), hSdl_eq, hSL_eq]
  have hinj_map : ∀ {a b : List CTree}, a.map (CTree.mapLabels bumpFromTwo) = b.map (CTree.mapLabels bumpFromTwo) → a = b := by
    intro a b h
    have h1 := congrArg (List.map (CTree.mapLabels unbumpFromTwo)) h
    have hid : ∀ l : List CTree, (l.map (CTree.mapLabels bumpFromTwo)).map (CTree.mapLabels unbumpFromTwo) = l := by
      intro l; rw [List.map_map]; conv_rhs => rw [← List.map_id l]
      apply List.map_congr_left; intro c _
      simp only [Function.comp_def, CTree.mapLabels_comp]
      have : (fun x => unbumpFromTwo (bumpFromTwo x)) = id := funext unbump_bump
      rw [this, CTree.mapLabels_id]; rfl
    rwa [hid, hid] at h1
  rw [hinj_map hbL_eq, hinj_map hbS_eq, hinj_map hbR_eq]

-- Helper: par of S when contracting internal 1 in T with par(T) != 1
lemma CTree.contract_one_par {n : ℕ} {left right sub : List CTree}
    (ht : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).isCallan (n + 1))
    (hsub : sub ≠ []) (hpar : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).par ≠ 1) :
    let S := CTree.node 0 ((left ++ sub ++ right).map CTree.shiftDown)
    S.par = (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).par - 1 := by
  intro S
  cases right with
  | nil =>
    -- 1 is the rightmost root child of T!
    have hsub_sp := List.dropLast_append_getLast hsub
    set cLast := sub.getLast hsub
    have hT_rm : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ [])).rmParent =
        (CTree.node 1 sub).rmParent := by
      simp only [List.append_nil, CTree.rmParent_node_append]
      simp [CTree.children, hsub]
    have h1_rm : (CTree.node 1 sub).rmParent = if cLast.children.isEmpty then 1 else cLast.rmParent := by
      rw [← hsub_sp, CTree.rmParent_node_append]
    have hS_rm : S.rmParent = if cLast.children.isEmpty then 0 else cLast.rmParent - 1 := by
      have hS_eq : S = CTree.node 0 ((left ++ sub.dropLast).map CTree.shiftDown ++ [cLast.shiftDown]) := by
        simp only [S, List.append_nil]; conv_lhs => rw [← hsub_sp]; rw [← List.append_assoc, List.map_append, List.map_singleton]
      rw [hS_eq, CTree.rmParent_node_append]
      have hemp : cLast.shiftDown.children.isEmpty = cLast.children.isEmpty := by
        cases cLast with | node v cs => simp [CTree.shiftDown, CTree.mapLabels_node, CTree.children]
      rw [hemp]
      split_ifs with h
      · rfl
      · exact CTree.mapLabels_rmParent (· - 1) cLast
    simp only [CTree.par, hT_rm, h1_rm, hS_rm]
    split_ifs with h
    · omega
    · have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1 (CTree.node 1 sub) (by simp)
      have hinc_c := (CTree.isIncreasing_node 1 sub).1 hinc.2 cLast (List.getLast_mem hsub)
      have hm := cLast.rmParent_mem_labels
      rcases CTree.isIncreasing_val_lt cLast hinc_c.2 cLast.rmParent hm with heq | hlt <;> omega
  | cons rHd rTl =>
    have hr_ne : rHd :: rTl ≠ [] := List.cons_ne_nil _ _
    have hr_sp := List.dropLast_append_getLast hr_ne
    set cLast := (rHd :: rTl).getLast hr_ne
    have hT_rm : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ (rHd :: rTl))).rmParent =
        if cLast.children.isEmpty then 0 else cLast.rmParent := by
      rw [← hr_sp, ← List.append_assoc, CTree.rmParent_node_append]
    have hcLast_ne : ¬ cLast.children.isEmpty := by
      intro hemp; apply hpar
      simp only [CTree.par, hT_rm, hemp, ↓reduceIte]
    have hS_rm : S.rmParent = cLast.rmParent - 1 := by
      have hS_eq : S = CTree.node 0 ((left ++ sub ++ (rHd :: rTl).dropLast).map CTree.shiftDown ++ [cLast.shiftDown]) := by
        simp only [S]; conv_lhs => rw [← hr_sp]; rw [← List.append_assoc, List.map_append, List.map_singleton]
      rw [hS_eq, CTree.rmParent_node_append]
      have hemp : cLast.shiftDown.children.isEmpty = cLast.children.isEmpty := by
        cases cLast with | node v cs => simp [CTree.shiftDown, CTree.mapLabels_node, CTree.children]
      rw [hemp, if_neg hcLast_ne]
      exact CTree.mapLabels_rmParent (· - 1) cLast
    have hrm_ge2 : 2 ≤ cLast.rmParent := by
      have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1 cLast (by simp [cLast, List.getLast_mem hr_ne])
      have hne1 : cLast.rmParent ≠ 1 := by
        intro h1
        have hnd := CTree.nodup_labels_of_isCallan ht
        rw [CTree.labels_node, List.nodup_cons, List.flatMap_append, List.flatMap_append, List.flatMap_singleton] at hnd
        have h12 := (List.nodup_append.1 hnd.2).2.2
        exact h12 1 (List.mem_append_right _ (CTree.val_mem_labels (CTree.node 1 sub)))
          1 (List.mem_flatMap.2 ⟨cLast, List.getLast_mem hr_ne, by rw [← h1]; exact cLast.rmParent_mem_labels⟩) rfl
      have hm := cLast.rmParent_mem_labels
      rcases CTree.isIncreasing_val_lt cLast hinc.2 cLast.rmParent hm with heq | hlt <;> omega
    simp only [CTree.par, hT_rm, if_neg hcLast_ne, hS_rm]; omega

-- Helper: par of Q when deleting leaf 1 in T with par(T) != 1
lemma CTree.delete_leaf_one_par {n : ℕ} {rest : List CTree}
    (ht : (CTree.node 0 (CTree.node 1 [] :: rest)).isCallan (n + 1))
    (hpar : (CTree.node 0 (CTree.node 1 [] :: rest)).par ≠ 1) :
    let Q := CTree.node 0 (rest.map CTree.shiftDown)
    2 ≤ Q.par := by
  intro Q
  have hrest_ne : rest ≠ [] := by
    intro hnil; subst hnil; apply hpar
    have : (CTree.node 0 [CTree.node 1 []]).rmParent = 0 := by
      simpa [CTree.children] using CTree.rmParent_node_append 0 [] (CTree.node 1 [])
    simp [CTree.par, this]
  have hr_sp := List.dropLast_append_getLast hrest_ne
  set cLast := rest.getLast hrest_ne
  have hT_rm : (CTree.node 0 (CTree.node 1 [] :: rest)).rmParent =
      if cLast.children.isEmpty then 0 else cLast.rmParent := by
    have : CTree.node 1 [] :: rest = (CTree.node 1 [] :: rest.dropLast) ++ [cLast] := by
      rw [List.cons_append, hr_sp]
    rw [this, CTree.rmParent_node_append]
  have hcLast_ne : ¬ cLast.children.isEmpty := by
    intro hemp; apply hpar; simp [CTree.par, hT_rm, hemp]
  have hQ_rm : Q.rmParent = cLast.rmParent - 1 := by
    have hQ_eq : Q = CTree.node 0 (rest.dropLast.map CTree.shiftDown ++ [cLast.shiftDown]) := by
      simp only [Q]; conv_lhs => rw [← hr_sp]; rw [List.map_append, List.map_singleton]
    rw [hQ_eq, CTree.rmParent_node_append]
    have hemp : cLast.shiftDown.children.isEmpty = cLast.children.isEmpty := by
      cases cLast with | node v cs => simp [CTree.shiftDown, CTree.mapLabels_node, CTree.children]
    rw [hemp, if_neg hcLast_ne]
    exact CTree.mapLabels_rmParent (· - 1) cLast
  have hrm_ge2 : 2 ≤ cLast.rmParent := by
    have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1 cLast (List.mem_cons_of_mem _ (List.getLast_mem hrest_ne))
    have hne1 : cLast.rmParent ≠ 1 := by
      intro h1
      have hnd := CTree.nodup_labels_of_isCallan ht
      rw [CTree.labels_node, List.nodup_cons, List.flatMap_cons, CTree.labels_node, List.flatMap_nil] at hnd
      exact (List.nodup_cons.1 hnd.2).1 (List.mem_flatMap.2 ⟨cLast, List.getLast_mem hrest_ne, by rw [← h1]; exact cLast.rmParent_mem_labels⟩)
    have hm := cLast.rmParent_mem_labels
    rcases CTree.isIncreasing_val_lt cLast hinc.2 cLast.rmParent hm with heq | hlt <;> omega
  simp only [CTree.par, hQ_rm]; omega

-- Main inductive theorem for thetaN: isCallan, deg, f = g
lemma thetaN_props (n : ℕ) :
    ∀ t : CTree, t.isCallan n →
      (thetaN n t).isCallan n ∧
      (thetaN n t).children.length = t.children.length ∧
      (1 ≤ n → (thetaN n t).f = t.g) := by
  induction n with
  | zero =>
    intro t ht; simp [thetaN, ht]
  | succ n ih =>
    intro t ht
    cases t with | node v cs =>
    have hv : v = 0 := ht.1; subst hv
    simp only [thetaN]
    by_cases hpar : (CTree.node 0 cs).par = 1
    · rw [if_pos hpar]
      obtain ⟨segPref, heq⟩ := (CTree.par_eq_one_iff ht).1 hpar
      have hcs : cs = segPref ++ [CTree.node (n + 1) []] := by cases heq; rfl
      subst hcs
      have hdl : (CTree.node 0 (segPref ++ [CTree.node (n + 1) []])).children.dropLast = segPref := by
        simp [CTree.children]
      rw [hdl]
      have hinit_c := CTree.dropLast_isCallan_of_par_one ht
      refine ⟨CTree.growLeaf_isCallan hinit_c, ?_, fun _ => ?_⟩
      · exact (CTree.growLeaf_deg (CTree.node 0 segPref)).trans (by simp [CTree.children])
      · rw [CTree.growLeaf_f]; simp [CTree.g, hpar]
    · rw [if_neg hpar]
      obtain ⟨left, sub, right, rfl⟩ := CTree.exists_one_child ht
      have hnot := (CTree.one_child_not_in_left ht).1
      have hidx : findOneIdx (left ++ [CTree.node 1 sub] ++ right) = left.length := findOneIdx_eq hnot
      have hget : (left ++ [CTree.node 1 sub] ++ right)[left.length]? = some (CTree.node 1 sub) := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; simp
      simp only [CTree.children, hidx, hget]
      cases sub with
      | nil =>
        have hl : left = [] := CTree.one_leaf_is_leftmost ht
        subst hl
        simp only [List.nil_append, List.singleton_append, List.tail_cons]
        have hht : (CTree.node 0 (CTree.node 1 [] :: right)).isCallan (n + 1) := by simpa using ht
        have hpar' : (CTree.node 0 (CTree.node 1 [] :: right)).par ≠ 1 := by simpa using hpar
        obtain ⟨hQ_c, _⟩ := CTree.delete_leaf_one_isCallan hht
        have hQ_par := CTree.delete_leaf_one_par hht hpar'
        cases n with
        | zero =>
          exfalso
          have hQ0 := (CTree.isCallan_zero_iff _).1 hQ_c
          rw [hQ0] at hQ_par; simp [CTree.par, CTree.rmParent_node_nil] at hQ_par
        | succ n' =>
          obtain ⟨hthQ_c, hthQ_deg, hthQ_f⟩ := ih _ hQ_c
          have hQ_f_pos := CTree.f_pos_of_isCallan hQ_c
          have hthQ_f2 : 2 ≤ (thetaN (n' + 1) (CTree.node 0 (right.map CTree.shiftDown))).f := by
            rw [hthQ_f (by omega)]; simp only [CTree.g]; omega
          obtain ⟨hc, hdeg, hf, _⟩ := thetaCaseIII_props hthQ_c hthQ_f2
          refine ⟨hc, ?_, fun _ => ?_⟩
          · change (thetaCaseIII (thetaN (n' + 1) (CTree.node 0 (right.map CTree.shiftDown)))).children.length = _
            rw [hdeg, hthQ_deg]; simp [CTree.children]
          · rw [hf]
            have hf1 : (CTree.node 0 (CTree.node 1 [] :: right)).f = 1 := by
              simp [CTree.f, CTree.leaves_node_cons, CTree.leaves_node_nil]
            have hp_ge2 : 2 ≤ (CTree.node 0 (CTree.node 1 [] :: right)).par := by
              have := CTree.par_pos (CTree.node 0 (CTree.node 1 [] :: right)); omega
            simp only [CTree.g, hf1]; omega
      | cons sHd sTl =>
        set sub := sHd :: sTl
        have hsub_ne : sub ≠ [] := List.cons_ne_nil _ _
        have htk : (left ++ [CTree.node 1 sub] ++ right).take left.length = left := by
          rw [List.append_assoc]; exact List.take_left
        have hdp : (left ++ [CTree.node 1 sub] ++ right).drop (left.length + 1) = right := by
          have hlen : (left ++ [CTree.node 1 sub]).length = left.length + 1 := by simp
          rw [← hlen]; exact List.drop_left
        rw [htk, hdp]
        change (CTree.growInternal left.length sub.length (thetaN n (CTree.node 0 ((left ++ sub ++ right).map CTree.shiftDown)))).isCallan (n + 1) ∧
          (CTree.growInternal left.length sub.length (thetaN n (CTree.node 0 ((left ++ sub ++ right).map CTree.shiftDown)))).children.length = (left ++ [CTree.node 1 sub] ++ right).length ∧
          (1 ≤ n + 1 → (CTree.growInternal left.length sub.length (thetaN n (CTree.node 0 ((left ++ sub ++ right).map CTree.shiftDown)))).f = (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).g)
        set S := CTree.node 0 ((left ++ sub ++ right).map CTree.shiftDown)
        obtain ⟨hS_c, hS_grow⟩ := CTree.contract_one_isCallan ht hsub_ne
        have hS_par := CTree.contract_one_par ht hsub_ne hpar
        obtain ⟨hthS_c, hthS_deg, hthS_f⟩ := ih S hS_c
        have hsub_pos : 1 ≤ sub.length := by simp [sub]
        have hle_deg : left.length + sub.length ≤ (thetaN n S).children.length := by
          rw [hthS_deg]; simp [S, CTree.children]
        refine ⟨CTree.growInternal_isCallan hthS_c hsub_pos hle_deg, ?_, fun _ => ?_⟩
        · rw [CTree.growInternal_deg _ hle_deg, hthS_deg]
          simp [S, CTree.children]; omega
        · rw [CTree.growInternal_f _ hsub_pos hle_deg]
          have hn_pos : 1 ≤ n := by
            cases n with
            | zero =>
              have hS0 := (CTree.isCallan_zero_iff S).1 hS_c
              have : S.children = [] := by rw [hS0]; rfl
              simp [S, CTree.children, sub] at this
            | succ _ => omega
          rw [hthS_f hn_pos]
          have hT_f : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).f = S.f + 1 := by
            have := CTree.growInternal_f (i := left.length) (b := sub.length) S hsub_pos (by simp [S, CTree.children])
            rwa [hS_grow] at this
          have hT_par_ge2 : 2 ≤ (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).par := by
            have := CTree.par_pos (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)); omega
          dsimp only at hS_par
          have hS_par' : S.par = (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).par - 1 := hS_par
          simp only [CTree.g, hS_par', hT_f]; omega

-- Helper: if t = node 0 (left ++ [node 1 sub] ++ right) is Callan with par != 1 and right != [], then 3 <= t.par
lemma CTree.par_ge_three_of_right_nonempty {n : ℕ} {left sub right : List CTree}
    (ht : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).isCallan (n + 1))
    (hpar : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).par ≠ 1)
    (hr_ne : right ≠ []) :
    3 ≤ (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).par := by
  have hr_sp := List.dropLast_append_getLast hr_ne
  set cLast := right.getLast hr_ne
  have hT_rm : (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)).rmParent =
      if cLast.children.isEmpty then 0 else cLast.rmParent := by
    conv_lhs => rw [← hr_sp]
    rw [← List.append_assoc, CTree.rmParent_node_append]
  have hcLast_ne : ¬ cLast.children.isEmpty := by
    intro hemp; apply hpar; simp only [CTree.par, hT_rm, hemp, ↓reduceIte]
  have hinc := (CTree.isIncreasing_node 0 _).1 ht.2.2.1 cLast (by simp [cLast, List.getLast_mem hr_ne])
  have hne1 : cLast.rmParent ≠ 1 := by
    intro h1
    have hnd := CTree.nodup_labels_of_isCallan ht
    rw [CTree.labels_node, List.nodup_cons, List.flatMap_append, List.flatMap_append, List.flatMap_singleton] at hnd
    have h12 := (List.nodup_append.1 hnd.2).2.2
    exact h12 1 (List.mem_append_right _ (CTree.val_mem_labels (CTree.node 1 sub))) 1
      (List.mem_flatMap.2 ⟨cLast, List.getLast_mem hr_ne, by rw [← h1]; exact cLast.rmParent_mem_labels⟩) rfl
  have hm := cLast.rmParent_mem_labels
  have hge2 : 2 ≤ cLast.rmParent := by
    rcases CTree.isIncreasing_val_lt cLast hinc.2 cLast.rmParent hm with heq | hlt <;> omega
  simp only [CTree.par, hT_rm, ite_eq_right_iff]
  rw [if_neg hcLast_ne]; omega

-- Helper: growInternal uniquely recovers i, b, and t
lemma CTree.growInternal_eq_iff {n i₁ b₁ i₂ b₂ : ℕ} {t₁ t₂ : CTree}
    (ht₁ : t₁.isCallan n) (ht₂ : t₂.isCallan n)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hib₁ : i₁ + b₁ ≤ t₁.children.length) (hib₂ : i₂ + b₂ ≤ t₂.children.length)
    (heq : CTree.growInternal i₁ b₁ t₁ = CTree.growInternal i₂ b₂ t₂) :
    i₁ = i₂ ∧ b₁ = b₂ ∧ t₁ = t₂ := by
  cases t₁ with | node v₁ cs₁ =>
  cases t₂ with | node v₂ cs₂ =>
  have hv₁ : v₁ = 0 := ht₁.1; subst hv₁
  have hv₂ : v₂ = 0 := ht₂.1; subst hv₂
  simp only [CTree.growInternal, CTree.children, CTree.node.injEq, true_and] at heq
  set l₁ := cs₁.map CTree.shiftUp
  set l₂ := cs₂.map CTree.shiftUp
  have hnot₁ : ∀ c ∈ l₁.take i₁, c.val ≠ 1 := by
    intro c hc
    have hm := List.mem_of_mem_take hc
    simp only [l₁, List.mem_map] at hm; obtain ⟨c₀, hc₀, rfl⟩ := hm
    have hpos := ((CTree.isIncreasing_node 0 cs₁).1 ht₁.2.2.1 c₀ hc₀).1
    simp [CTree.shiftUp, CTree.mapLabels_val]; omega
  have hnot₂ : ∀ c ∈ l₂.take i₂, c.val ≠ 1 := by
    intro c hc
    have hm := List.mem_of_mem_take hc
    simp only [l₂, List.mem_map] at hm; obtain ⟨c₀, hc₀, rfl⟩ := hm
    have hpos := ((CTree.isIncreasing_node 0 cs₂).1 ht₂.2.2.1 c₀ hc₀).1
    simp [CTree.shiftUp, CTree.mapLabels_val]; omega
  have hi_eq : i₁ = i₂ := by
    have h1 := congrArg findOneIdx heq
    rw [findOneIdx_eq hnot₁, findOneIdx_eq hnot₂] at h1
    simp only [CTree.children] at hib₁ hib₂
    have hlen1 : (l₁.take i₁).length = i₁ := by simp [l₁]; omega
    have hlen2 : (l₂.take i₂).length = i₂ := by simp [l₂]; omega
    omega
  subst hi_eq
  have hlen1 : (l₁.take i₁).length = (l₂.take i₁).length := by
    simp only [CTree.children] at hib₁ hib₂; simp [l₁, l₂]; omega
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨_, hR⟩ := List.append_inj heq hlen1
  simp only [List.cons_append, List.nil_append, List.cons.injEq, CTree.node.injEq, true_and] at hR
  have hb_eq : b₁ = b₂ := by
    have hlen := congrArg List.length hR.1
    simp only [CTree.children] at hib₁ hib₂
    simp only [List.length_take, List.length_drop, l₁, l₂, List.length_map] at hlen
    omega
  subst hb_eq
  refine ⟨rfl, rfl, ?_⟩
  exact CTree.growInternal_injOn n i₁ b₁ ⟨ht₁, hib₁⟩ ⟨ht₂, hib₂⟩ (by
    simp only [CTree.growInternal, CTree.children, CTree.node.injEq, true_and]
    simpa [List.append_assoc] using heq)

-- Helper: in thetaCaseIII thQ, node 1 is NOT the last child of 0
lemma thetaCaseIII_one_not_last {n : ℕ} {thQ : CTree} (hq : thQ.isCallan (n + 1)) (hf : 2 ≤ thQ.f)
    {i b : ℕ} {u : CTree} (hu : u.isCallan (n + 1)) (hb : 1 ≤ b)
    (hib : i + b = u.children.length) :
    thetaCaseIII thQ ≠ CTree.growInternal i b u := by
  intro heq
  obtain ⟨hc, _, _, pref, cs1, cLast, suff, hform, _⟩ := thetaCaseIII_props hq hf
  rw [hform] at heq hc
  cases u with | node vu csu =>
  have hvu : vu = 0 := hu.1; subst hvu
  simp only [CTree.growInternal, CTree.children, CTree.node.injEq, true_and] at heq
  simp only [CTree.children] at hib
  have hdrop : (csu.map CTree.shiftUp).drop (i + b) = [] := by
    rw [List.drop_eq_nil_iff]; simp [hib]
  rw [hdrop, List.append_nil] at heq
  have hlast := congrArg List.getLast? heq
  have h1 : (pref ++ [CTree.node 1 cs1, cLast] ++ suff).getLast?.map CTree.val =
      ((csu.map CTree.shiftUp).take i ++ [CTree.node 1 (((csu.map CTree.shiftUp).drop i).take b)]).getLast?.map CTree.val :=
    congrArg (Option.map CTree.val) hlast
  rw [List.getLast?_concat] at h1
  have hne_rhs : cLast :: suff ≠ [] := List.cons_ne_nil _ _
  have hsp : pref ++ [CTree.node 1 cs1, cLast] ++ suff = (pref ++ [CTree.node 1 cs1]) ++ (cLast :: suff) := by
    simp [List.append_assoc]
  rw [hsp, List.getLast?_append_of_ne_nil _ hne_rhs] at h1
  rw [List.getLast?_eq_some_getLast hne_rhs] at h1
  simp only [Option.map_some, Option.some.injEq, CTree.val] at h1
  -- So (cLast :: suff).getLast has val = 1, contradicting uniqueness of val = 1 in hc!
  have hmem : (cLast :: suff).getLast hne_rhs ∈ cLast :: suff := List.getLast_mem hne_rhs
  have hnot_r := (CTree.one_child_not_in_left (by simpa [List.append_assoc] using hc)).2
  exact hnot_r _ hmem h1

-- Injectivity of thetaN
lemma thetaN_injOn (n : ℕ) : Set.InjOn (thetaN n) {t | t.isCallan n} := by
  induction n with
  | zero =>
    intro t₁ _ t₂ _ h; simpa [thetaN] using h
  | succ n ih =>
    -- Classify thetaN (n + 1) t into its 3 branches
    have hcase : ∀ t : CTree, t.isCallan (n + 1) →
        (t.par = 1 ∧ thetaN (n + 1) t = (CTree.node 0 t.children.dropLast).growLeaf ∧
          (thetaN (n + 1) t).f = 1) ∨
        (∃ (n' : ℕ) (hn : n = n' + 1) (right : List CTree),
          t = CTree.node 0 (CTree.node 1 [] :: right) ∧ t.par ≠ 1 ∧
          let Q := CTree.node 0 (right.map CTree.shiftDown)
          Q.isCallan (n' + 1) ∧ (thetaN (n' + 1) Q).isCallan (n' + 1) ∧
          2 ≤ (thetaN (n' + 1) Q).f ∧
          thetaN (n + 1) t = thetaCaseIII (thetaN (n' + 1) Q) ∧
          (thetaN (n + 1) t).f = 2) ∨
        (∃ (left sub right : List CTree),
          t = CTree.node 0 (left ++ [CTree.node 1 sub] ++ right) ∧ t.par ≠ 1 ∧ sub ≠ [] ∧
          let S := CTree.node 0 ((left ++ sub ++ right).map CTree.shiftDown)
          S.isCallan n ∧ CTree.growInternal left.length sub.length S = t ∧
          S.par = t.par - 1 ∧
          (thetaN n S).isCallan n ∧ (thetaN n S).children.length = S.children.length ∧
          left.length + sub.length ≤ (thetaN n S).children.length ∧
          thetaN (n + 1) t = CTree.growInternal left.length sub.length (thetaN n S) ∧
          (thetaN (n + 1) t).f = (thetaN n S).f + 1 ∧ 2 ≤ (thetaN (n + 1) t).f) := by
      intro t ht
      cases t with | node v cs =>
      have hv : v = 0 := ht.1; subst hv
      by_cases hpar : (CTree.node 0 cs).par = 1
      · left
        have hth : thetaN (n + 1) (CTree.node 0 cs) = (CTree.node 0 cs.dropLast).growLeaf := by
          simp [thetaN, hpar, CTree.children]
        exact ⟨hpar, hth, by rw [hth, CTree.growLeaf_f]⟩
      · obtain ⟨left, sub, right, rfl⟩ := CTree.exists_one_child ht
        have hnot := (CTree.one_child_not_in_left ht).1
        have hidx : findOneIdx (left ++ [CTree.node 1 sub] ++ right) = left.length := findOneIdx_eq hnot
        have hget : (left ++ [CTree.node 1 sub] ++ right)[left.length]? = some (CTree.node 1 sub) := by
          rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; simp
        cases sub with
        | nil =>
          right; left
          have hl : left = [] := CTree.one_leaf_is_leftmost ht; subst hl
          have hht : (CTree.node 0 (CTree.node 1 [] :: right)).isCallan (n + 1) := by simpa using ht
          have hpar' : (CTree.node 0 (CTree.node 1 [] :: right)).par ≠ 1 := by simpa using hpar
          obtain ⟨hQ_c, _⟩ := CTree.delete_leaf_one_isCallan hht
          have hQ_par := CTree.delete_leaf_one_par hht hpar'
          cases n with
          | zero =>
            exfalso
            have hQ0 := (CTree.isCallan_zero_iff _).1 hQ_c
            rw [hQ0] at hQ_par; simp [CTree.par, CTree.rmParent_node_nil] at hQ_par
          | succ n' =>
            obtain ⟨hthQ_c, _, hthQ_f⟩ := thetaN_props (n' + 1) _ hQ_c
            have hQ_f_pos := CTree.f_pos_of_isCallan hQ_c
            have hthQ_f2 : 2 ≤ (thetaN (n' + 1) (CTree.node 0 (right.map CTree.shiftDown))).f := by
              rw [hthQ_f (by omega)]; simp only [CTree.g]; omega
            have hth : thetaN (n' + 1 + 1) (CTree.node 0 ([] ++ [CTree.node 1 []] ++ right)) =
                thetaCaseIII (thetaN (n' + 1) (CTree.node 0 (right.map CTree.shiftDown))) := by
              simp only [List.nil_append, List.singleton_append]
              have hidx0 : findOneIdx (CTree.node 1 [] :: right) = 0 := rfl
              rw [thetaN]
              simp only [hpar', ↓reduceIte, CTree.children, hidx0, List.getElem?_cons_zero, List.tail_cons]
            refine ⟨n', rfl, right, by simp, hpar', hQ_c, hthQ_c, hthQ_f2, hth, ?_⟩
            rw [hth]; exact (thetaCaseIII_props hthQ_c hthQ_f2).2.2.1
        | cons sHd sTl =>
          right; right
          set sub := sHd :: sTl
          have hsub_ne : sub ≠ [] := List.cons_ne_nil _ _
          have htk : (left ++ [CTree.node 1 sub] ++ right).take left.length = left := by
            rw [List.append_assoc]; exact List.take_left
          have hdp : (left ++ [CTree.node 1 sub] ++ right).drop (left.length + 1) = right := by
            have hlen : (left ++ [CTree.node 1 sub]).length = left.length + 1 := by simp
            rw [← hlen]; exact List.drop_left
          set S := CTree.node 0 ((left ++ sub ++ right).map CTree.shiftDown)
          obtain ⟨hS_c, hS_grow⟩ := CTree.contract_one_isCallan ht hsub_ne
          have hS_par := CTree.contract_one_par ht hsub_ne hpar
          dsimp only at hS_par
          obtain ⟨hthS_c, hthS_deg, _⟩ := thetaN_props n S hS_c
          have hsub_pos : 1 ≤ sub.length := by simp [sub]
          have hle_deg : left.length + sub.length ≤ (thetaN n S).children.length := by
            rw [hthS_deg]; simp [S, CTree.children]
          have hth : thetaN (n + 1) (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right)) =
              CTree.growInternal left.length sub.length (thetaN n S) := by
            simp only [thetaN, if_neg hpar, CTree.children, hidx, hget, htk, hdp]
            rfl
          have hf_eq : (thetaN (n + 1) (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right))).f = (thetaN n S).f + 1 := by
            rw [hth]; exact CTree.growInternal_f (thetaN n S) hsub_pos hle_deg
          have hn_pos : 1 ≤ n := by
            cases n with
            | zero =>
              have hS0 := (CTree.isCallan_zero_iff S).1 hS_c
              have : S.children = [] := by rw [hS0]; rfl
              simp [S, CTree.children, sub] at this
            | succ _ => omega
          have hf_ge2 : 2 ≤ (thetaN (n + 1) (CTree.node 0 (left ++ [CTree.node 1 sub] ++ right))).f := by
            cases n with
            | zero => omega
            | succ n' => have := CTree.f_pos_of_isCallan hthS_c; omega
          exact ⟨left, sub, right, rfl, hpar, hsub_ne, hS_c, hS_grow, hS_par, hthS_c, hthS_deg, hle_deg, hth, hf_eq, hf_ge2⟩
    intro t₁ ht₁ t₂ ht₂ heq
    rcases hcase t₁ ht₁ with ⟨hpar₁, hth₁, hf₁⟩ | ⟨n', hn, r₁, rfl, hpar₁, hQ₁, hthQ₁, hfQ₁, hth₁, hf₁⟩ |
        ⟨l₁, s₁, r₁, rfl, hpar₁, hs₁, hS₁, hSg₁, hSp₁, hthS₁, hthSd₁, hle₁, hth₁, hf₁, hfg₁⟩
    · rcases hcase t₂ ht₂ with ⟨hpar₂, hth₂, hf₂⟩ | ⟨_, _, _, _, _, _, _, _, _, hf₂⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfg₂⟩
      · rw [hth₁, hth₂] at heq
        obtain ⟨i₁, hi₁⟩ := (CTree.par_eq_one_iff ht₁).1 hpar₁
        obtain ⟨i₂, hi₂⟩ := (CTree.par_eq_one_iff ht₂).1 hpar₂
        have hc₁ : (CTree.node 0 t₁.children.dropLast).isCallan n := by
          rw [hi₁]; simpa [CTree.children] using CTree.dropLast_isCallan_of_par_one (hi₁ ▸ ht₁)
        have hc₂ : (CTree.node 0 t₂.children.dropLast).isCallan n := by
          rw [hi₂]; simpa [CTree.children] using CTree.dropLast_isCallan_of_par_one (hi₂ ▸ ht₂)
        have hdl := CTree.growLeaf_injOn n hc₁ hc₂ heq
        rw [hi₁, hi₂] at hdl ⊢
        simp only [CTree.children, List.dropLast_concat, CTree.node.injEq, true_and] at hdl
        rw [hdl]
      · rw [heq] at hf₁; omega
      · rw [heq] at hf₁; omega
    · subst hn
      rcases hcase t₂ ht₂ with ⟨_, _, hf₂⟩ | ⟨n'', hn'', r₂, rfl, hpar₂, hQ₂, hthQ₂, hfQ₂, hth₂, hf₂⟩ |
          ⟨l₂, s₂, r₂, rfl, hpar₂, hs₂, hS₂, hSg₂, hSp₂, hthS₂, hthSd₂, hle₂, hth₂, hf₂, hfg₂⟩
      · rw [heq] at hf₁; omega
      · have hnn : n'' = n' := by omega
        subst hnn
        rw [hth₁, hth₂] at heq
        have hthQ_eq := thetaCaseIII_injOn n'' ⟨hthQ₁, hfQ₁⟩ ⟨hthQ₂, hfQ₂⟩ heq
        have hQ_eq := ih hQ₁ hQ₂ hthQ_eq
        have hgrow₁ := (CTree.delete_leaf_one_isCallan ht₁).2
        have hgrow₂ := (CTree.delete_leaf_one_isCallan ht₂).2
        rw [← hgrow₁, ← hgrow₂, hQ_eq]
      · exfalso
        have hfS₂ : (thetaN (n' + 1) (CTree.node 0 ((l₂ ++ s₂ ++ r₂).map CTree.shiftDown))).f = 1 := by rw [← heq, hf₁] at hf₂; omega
        rw [hth₁, hth₂] at heq
        have hS₂_g := (thetaN_props (n' + 1) _ hS₂).2.2 (by omega)
        rw [hfS₂] at hS₂_g
        have hS₂_f_pos := CTree.f_pos_of_isCallan hS₂
        have hS₂_par1 : (CTree.node 0 ((l₂ ++ s₂ ++ r₂).map CTree.shiftDown)).par = 1 := by
          simp only [CTree.g] at hS₂_g; omega
        have ht₂_par2 : (CTree.node 0 (l₂ ++ [CTree.node 1 s₂] ++ r₂)).par = 2 := by
          have := CTree.par_pos (CTree.node 0 (l₂ ++ [CTree.node 1 s₂] ++ r₂)); omega
        have hr₂_nil : r₂ = [] := by
          by_contra hrne
          have := CTree.par_ge_three_of_right_nonempty ht₂ hpar₂ hrne; omega
        have hib_eq : l₂.length + s₂.length = (thetaN (n' + 1) (CTree.node 0 ((l₂ ++ s₂ ++ r₂).map CTree.shiftDown))).children.length := by
          rw [hthSd₂, hr₂_nil]; simp [CTree.children]
        exact thetaCaseIII_one_not_last hthQ₁ hfQ₁ hthS₂ (List.length_pos_iff.2 hs₂) hib_eq heq
    · rcases hcase t₂ ht₂ with ⟨_, _, hf₂⟩ | ⟨n', hn, r₂, rfl, hpar₂, hQ₂, hthQ₂, hfQ₂, hth₂, hf₂⟩ |
          ⟨l₂, s₂, r₂, rfl, hpar₂, hs₂, hS₂, hSg₂, hSp₂, hthS₂, hthSd₂, hle₂, hth₂, hf₂, hfg₂⟩
      · rw [heq] at hfg₁; omega
      · subst hn; exfalso
        have hfS₁ : (thetaN (n' + 1) (CTree.node 0 ((l₁ ++ s₁ ++ r₁).map CTree.shiftDown))).f = 1 := by rw [heq, hf₂] at hf₁; omega
        rw [hth₁, hth₂] at heq
        have hS₁_g := (thetaN_props (n' + 1) _ hS₁).2.2 (by omega)
        rw [hfS₁] at hS₁_g
        have hS₁_f_pos := CTree.f_pos_of_isCallan hS₁
        have hS₁_par1 : (CTree.node 0 ((l₁ ++ s₁ ++ r₁).map CTree.shiftDown)).par = 1 := by
          simp only [CTree.g] at hS₁_g; omega
        have ht₁_par2 : (CTree.node 0 (l₁ ++ [CTree.node 1 s₁] ++ r₁)).par = 2 := by
          have := CTree.par_pos (CTree.node 0 (l₁ ++ [CTree.node 1 s₁] ++ r₁)); omega
        have hr₁_nil : r₁ = [] := by
          by_contra hrne
          have := CTree.par_ge_three_of_right_nonempty ht₁ hpar₁ hrne; omega
        have hib_eq : l₁.length + s₁.length = (thetaN (n' + 1) (CTree.node 0 ((l₁ ++ s₁ ++ r₁).map CTree.shiftDown))).children.length := by
          rw [hthSd₁, hr₁_nil]; simp [CTree.children]
        exact thetaCaseIII_one_not_last hthQ₂ hfQ₂ hthS₁ (List.length_pos_iff.2 hs₁) hib_eq heq.symm
      · rw [hth₁, hth₂] at heq
        obtain ⟨hl_eq, hs_eq, hthS_eq⟩ := CTree.growInternal_eq_iff hthS₁ hthS₂
          (List.length_pos_iff.2 hs₁) (List.length_pos_iff.2 hs₂) hle₁ hle₂ heq
        have hS_eq := ih hS₁ hS₂ hthS_eq
        rw [← hSg₁, ← hSg₂, hl_eq, hs_eq, hS_eq]

lemma thetaN_bijOn (n : ℕ) :
    Set.BijOn (thetaN n) {t | t.isCallan n} {t | t.isCallan n} := by
  have hfin := (CallanTree_ncard n).1
  have hmaps : Set.MapsTo (thetaN n) {t | t.isCallan n} {t | t.isCallan n} :=
    fun t ht => (thetaN_props n t ht).1
  have hinj := thetaN_injOn n
  exact hfin.injOn_iff_bijOn_of_mapsTo hmaps |>.1 hinj

-- Piece D2: Order-preserving standardization, Psi bijection Av(23-1-4) <-> CallanTree, and wishpool_solution

noncomputable def unstd (s : Finset ℕ) (k : ℕ) : ℕ :=
  if hk : k < s.card then (s.orderIsoOfFin rfl ⟨k, hk⟩).val else 0

noncomputable def std (s : Finset ℕ) (x : ℕ) : ℕ :=
  if hx : x ∈ s then ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩).val else 0

lemma unstd_mem {s : Finset ℕ} {k : ℕ} (hk : k < s.card) : unstd s k ∈ s := by
  simp only [unstd, dif_pos hk]
  exact (s.orderIsoOfFin rfl ⟨k, hk⟩).property

lemma std_lt {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : std s x < s.card := by
  simp only [std, dif_pos hx]
  exact ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt

lemma unstd_std {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : unstd s (std s x) = x := by
  have hlt : ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩).val < s.card := ((s.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt
  simp only [unstd, std, dif_pos hx, dif_pos hlt]
  have h := (s.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩
  exact congrArg Subtype.val h

lemma std_unstd {s : Finset ℕ} {k : ℕ} (hk : k < s.card) : std s (unstd s k) = k := by
  have hmem := unstd_mem hk
  simp only [std, dif_pos hmem]
  have hsub : (⟨unstd s k, hmem⟩ : s) = s.orderIsoOfFin rfl ⟨k, hk⟩ := by
    apply Subtype.ext; simp [unstd, dif_pos hk]
  rw [hsub, OrderIso.symm_apply_apply]

lemma unstd_lt_iff {s : Finset ℕ} {i j : ℕ} (hi : i < s.card) (hj : j < s.card) :
    unstd s i < unstd s j ↔ i < j := by
  simp only [unstd, dif_pos hi, dif_pos hj]
  exact (s.orderIsoOfFin rfl).lt_iff_lt

lemma unstd_le_iff {s : Finset ℕ} {i j : ℕ} (hi : i < s.card) (hj : j < s.card) :
    unstd s i ≤ unstd s j ↔ i ≤ j := by
  simp only [unstd, dif_pos hi, dif_pos hj]
  exact (s.orderIsoOfFin rfl).le_iff_le

lemma std_lt_iff {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) :
    std s x < std s y ↔ x < y := by
  rw [← unstd_lt_iff (std_lt hx) (std_lt hy), unstd_std hx, unstd_std hy]

lemma unstd_inj {s : Finset ℕ} {i j : ℕ} (hi : i < s.card) (hj : j < s.card)
    (h : unstd s i = unstd s j) : i = j := by
  have h1 := unstd_lt_iff hi hj
  have h2 := unstd_lt_iff hj hi
  omega

lemma std_inj {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s)
    (h : std s x = std s y) : x = y := by
  have h1 := unstd_std hx; have h2 := unstd_std hy; rw [← h1, ← h2, h]

lemma unstd_max {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    x ≤ unstd s (s.card - 1) := by
  have hlt := std_lt hx
  have hle : std s x ≤ s.card - 1 := by omega
  have h1 : unstd s (std s x) ≤ unstd s (s.card - 1) := (unstd_le_iff hlt (by omega)).2 hle
  rwa [unstd_std hx] at h1

lemma list_perm_range_iff {l : List ℕ} {n : ℕ} :
    l.Perm (List.range n) ↔ l.Nodup ∧ l.length = n ∧ ∀ x ∈ l, x < n := by
  constructor
  · intro hp
    exact ⟨hp.nodup_iff.2 List.nodup_range, hp.length_eq.trans List.length_range,
      fun x hx => List.mem_range.1 (hp.mem_iff.1 hx)⟩
  · rintro ⟨hnd, hlen, hlt⟩
    rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
    intro x
    constructor
    · intro hx; exact List.mem_range.2 (hlt x hx)
    · intro hx
      by_contra hnot
      have hsub : l.toFinset ⊆ (Finset.range n).erase x := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_range]
        exact ⟨fun h => hnot (h ▸ List.mem_toFinset.1 hy), hlt y (List.mem_toFinset.1 hy)⟩
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem (Finset.mem_range.2 (List.mem_range.1 hx)),
        Finset.card_range] at hc
      have hpos : 0 < n := by have := List.mem_range.1 hx; omega
      omega

lemma map_std_perm_range {l : List ℕ} (hnd : l.Nodup) :
    (l.map (std l.toFinset)).Perm (List.range l.length) := by
  rw [list_perm_range_iff]
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  refine ⟨?_, by simp, ?_⟩
  · rw [List.nodup_map_iff_inj_on hnd]
    intro x hx y hy heq
    exact std_inj (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hy) heq
  · intro y hy
    rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
    rw [← hcard]; exact std_lt (List.mem_toFinset.2 hx)

lemma map_unstd_nodup {s : Finset ℕ} {l : List ℕ} (hp : l.Perm (List.range s.card)) :
    (l.map (unstd s)).Nodup ∧ (l.map (unstd s)).toFinset = s := by
  have ⟨hnd, _, hlt⟩ := list_perm_range_iff.1 hp
  have hnd' : (l.map (unstd s)).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro x hx y hy heq
    exact unstd_inj (hlt x hx) (hlt y hy) heq
  refine ⟨hnd', ?_⟩
  ext x
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact unstd_mem (hlt k hk)
  · intro hx
    exact ⟨std s x, hp.mem_iff.2 (List.mem_range.2 (std_lt hx)), unstd_std hx⟩

lemma map_std_unstd {s : Finset ℕ} {l : List ℕ} (hp : l.Perm (List.range s.card)) :
    (l.map (unstd s)).map (std s) = l := by
  rw [List.map_map]
  have hlt := (list_perm_range_iff.1 hp).2.2
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro k hk; simp only [Function.comp_def, id_eq]; exact std_unstd (hlt k hk)

lemma map_unstd_std {l : List ℕ} :
    (l.map (std l.toFinset)).map (unstd l.toFinset) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx; simp only [Function.comp_def, id_eq]; exact unstd_std (List.mem_toFinset.2 hx)

lemma av2314_map_order {l : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x < f y ↔ x < y) :
    Av2314List (l.map f) ↔ Av2314List l := by
  constructor
  · intro h i₁ i₃ i₄ h1 h3 h4 h13 h34 ⟨h31, h12, h24⟩
    have h1' : i₁ + 1 < (l.map f).length := by simp [h1]
    have h3' : i₃ < (l.map f).length := by simp [h3]
    have h4' : i₄ < (l.map f).length := by simp [h4]
    apply h i₁ i₃ i₄ h1' h3' h4' h13 h34
    simp only [List.getElem_map]
    exact ⟨(hf _ (List.getElem_mem _) _ (List.getElem_mem _)).2 h31,
           (hf _ (List.getElem_mem _) _ (List.getElem_mem _)).2 h12,
           (hf _ (List.getElem_mem _) _ (List.getElem_mem _)).2 h24⟩
  · intro h i₁ i₃ i₄ h1 h3 h4 h13 h34 ⟨h31, h12, h24⟩
    simp only [List.length_map] at h1 h3 h4
    simp only [List.getElem_map] at h31 h12 h24
    apply h i₁ i₃ i₄ h1 h3 h4 h13 h34
    exact ⟨(hf _ (List.getElem_mem _) _ (List.getElem_mem _)).1 h31,
           (hf _ (List.getElem_mem _) _ (List.getElem_mem _)).1 h12,
           (hf _ (List.getElem_mem _) _ (List.getElem_mem _)).1 h24⟩

-- fPermAux l d: min of second elements of ascents in l, with default d
def fPermAux : List ℕ → ℕ → ℕ
  | [], d => d
  | [_], d => d
  | a :: b :: rest, d =>
    if a < b then min b (fPermAux (b :: rest) d)
    else fPermAux (b :: rest) d

def fPerm (l : List ℕ) : ℕ := fPermAux l l.length

lemma fPermAux_le_default (l : List ℕ) (d : ℕ) : fPermAux l d ≤ d := by
  induction l with
  | nil => simp [fPermAux]
  | cons a tl ih =>
    cases tl with
    | nil => simp [fPermAux]
    | cons b rest =>
      simp only [fPermAux]; split_ifs
      · exact le_trans (min_le_right _ _) ih
      · exact ih

lemma fPermAux_le_ascent (l : List ℕ) (d : ℕ) (i : ℕ) (hi : i + 1 < l.length)
    (hasc : l[i] < l[i + 1]) : fPermAux l d ≤ l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases tl with
    | nil => simp at hi
    | cons b rest =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hasc ⊢
        simp only [fPermAux, if_pos hasc]
        exact min_le_left _ _
      | succ i' =>
        simp only [List.getElem_cons_succ] at hasc ⊢
        have hi' : i' + 1 < (b :: rest).length := by simp at hi ⊢; omega
        have hrec := ih i' hi' hasc
        simp only [fPermAux]; split_ifs
        · exact le_trans (min_le_right _ _) hrec
        · exact hrec

lemma fPermAux_eq_default_or_ascent (l : List ℕ) (d : ℕ) :
    fPermAux l d = d ∨
    ∃ i : ℕ, ∃ hi : i + 1 < l.length, l[i] < l[i + 1] ∧ fPermAux l d = l[i + 1] := by
  induction l with
  | nil => left; rfl
  | cons a tl ih =>
    cases tl with
    | nil => left; rfl
    | cons b rest =>
      simp only [fPermAux]
      split_ifs with hab
      · rcases le_total b (fPermAux (b :: rest) d) with hle | hle
        · right; rw [min_eq_left hle]
          exact ⟨0, by simp, hab, rfl⟩
        · rw [min_eq_right hle]
          rcases ih with hd | ⟨i, hi, hasc, heq⟩
          · left; exact hd
          · right; exact ⟨i + 1, by simp at hi ⊢; omega, hasc, heq⟩
      · rcases ih with hd | ⟨i, hi, hasc, heq⟩
        · left; exact hd
        · right; exact ⟨i + 1, by simp at hi ⊢; omega, hasc, heq⟩

lemma fPermAux_map_order {l : List ℕ} {d : ℕ} {f : ℕ → ℕ}
    (hxd : ∀ x ∈ l, x < d)
    (hf_lt : ∀ x ∈ l, ∀ y ∈ l, f x < f y ↔ x < y)
    (hf_d : ∀ x ∈ l, f x < f d) :
    fPermAux (l.map f) (f d) = f (fPermAux l d) := by
  induction l with
  | nil => simp [fPermAux]
  | cons a tl ih =>
    cases tl with
    | nil => simp [fPermAux]
    | cons b rest =>
      have ih' := ih (fun x hx => hxd x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => hf_lt x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        (fun x hx => hf_d x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, fPermAux] at ih' ⊢
      have hab_iff : f a < f b ↔ a < b :=
        hf_lt a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
      by_cases hab : a < b
      · rw [if_pos (hab_iff.2 hab), if_pos hab, ih']
        have hb_mem : b ∈ a :: b :: rest := List.mem_cons_of_mem _ List.mem_cons_self
        rcases fPermAux_eq_default_or_ascent (b :: rest) d with hd | ⟨i, hi, _, heq⟩
        · rw [hd]
          have hbd : b < d := hxd b hb_mem
          rw [min_eq_left (le_of_lt hbd), min_eq_left (le_of_lt (hf_d b hb_mem))]
        · rw [heq]
          have hmem : (b :: rest)[i + 1] ∈ a :: b :: rest := List.mem_cons_of_mem _ (List.getElem_mem _)
          rcases lt_trichotomy b (b :: rest)[i + 1] with h1 | h1 | h1
          · rw [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt ((hf_lt _ hb_mem _ hmem).2 h1))]
          · rw [h1]; simp
          · rw [min_eq_right (le_of_lt h1), min_eq_right (le_of_lt ((hf_lt _ hmem _ hb_mem).2 h1))]
      · rw [if_neg (mt hab_iff.1 hab), if_neg hab, ih']

lemma fPermAux_append_zero_nil (L : List ℕ) (d : ℕ) (hL : ∀ x ∈ L, 0 < x) :
    fPermAux (L ++ [0]) d = fPermAux L d := by
  induction L with
  | nil => simp [fPermAux]
  | cons a tl ih =>
    cases tl with
    | nil =>
      have ha : 0 < a := hL a List.mem_cons_self
      simp only [List.singleton_append, fPermAux, if_neg (by omega : ¬ a < 0)]
    | cons b rest =>
      have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      simp only [List.cons_append, fPermAux] at ih' ⊢
      split_ifs <;> rw [ih']

lemma fPermAux_append_zero_cons (L : List ℕ) (rHd : ℕ) (rTl : List ℕ) (d : ℕ)
    (hL : ∀ x ∈ L, 0 < x) (hrHd : 0 < rHd) :
    fPermAux (L ++ [0] ++ (rHd :: rTl)) d = min (fPermAux L d) (min rHd (fPermAux (rHd :: rTl) d)) := by
  induction L with
  | nil =>
    simp only [List.nil_append, List.singleton_append, fPermAux, if_pos hrHd]
    have hle : min rHd (fPermAux (rHd :: rTl) d) ≤ d := le_trans (min_le_right _ _) (fPermAux_le_default _ _)
    rw [min_eq_right hle]
  | cons a tl ih =>
    cases tl with
    | nil =>
      have ha : 0 < a := hL a List.mem_cons_self
      simp only [List.singleton_append, List.cons_append, List.nil_append, fPermAux, if_neg (by omega : ¬ a < 0), if_pos hrHd]
      have hle : min rHd (fPermAux (rHd :: rTl) d) ≤ d := le_trans (min_le_right _ _) (fPermAux_le_default _ _)
      rw [min_eq_right hle]
    | cons b rest =>
      have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      simp only [List.cons_append, fPermAux] at ih' ⊢
      split_ifs
      · rw [ih', min_assoc]
      · rw [ih']

-- Splitting Av2314List at 0
lemma getElem_split_left {L R : List ℕ} {k : ℕ} (hk : k < L.length) (h : k < (L ++ [0] ++ R).length) :
    (L ++ [0] ++ R)[k]'h = L[k]'hk := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk]

lemma getElem_split_zero (L R : List ℕ) (h : L.length < (L ++ [0] ++ R).length) :
    (L ++ [0] ++ R)[L.length]'h = 0 := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
  simp

lemma getElem_split_right {L R : List ℕ} {k : ℕ} (hk : L.length + 1 ≤ k) (h : k < (L ++ [0] ++ R).length) :
    (L ++ [0] ++ R)[k]'h = R[k - (L.length + 1)]'(by simp at h; omega) := by
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp

lemma av2314_split_zero {L R : List ℕ} {n : ℕ}
    (hp : (L ++ [0] ++ R).Perm (List.range n)) :
    Av2314List (L ++ [0] ++ R) ↔
      Av2314List L ∧ Av2314List R ∧ ∀ r ∈ R, r < fPermAux L n := by
  have ⟨hnd, hlen, hlt⟩ := list_perm_range_iff.1 hp
  have hL_pos : ∀ x ∈ L, 0 < x := by
    intro x hx
    by_contra h0; have hx0 : x = 0 := by omega
    subst hx0
    rw [List.append_assoc, List.nodup_append] at hnd
    exact hnd.2.2 0 hx 0 (List.mem_cons_self) rfl
  have hR_pos : ∀ x ∈ R, 0 < x := by
    intro x hx
    by_contra h0; have hx0 : x = 0 := by omega
    subst hx0
    rw [List.append_assoc, List.nodup_append] at hnd
    exact (List.nodup_cons.1 hnd.2.1).1 hx
  constructor
  · intro hav
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₃ i₄ h1 h3 h4 h13 h34 ⟨h31, h12, h24⟩
      apply hav i₁ i₃ i₄ (by simp; omega) (by simp; omega) (by simp; omega) h13 h34
      rw [getElem_split_left h3, getElem_split_left (by omega), getElem_split_left h1, getElem_split_left h4]
      exact ⟨h31, h12, h24⟩
    · intro i₁ i₃ i₄ h1 h3 h4 h13 h34 ⟨h31, h12, h24⟩
      set off := L.length + 1
      apply hav (off + i₁) (off + i₃) (off + i₄) (by simp [off]; omega) (by simp [off]; omega) (by simp [off]; omega) (by omega) (by omega)
      rw [getElem_split_right (by omega), getElem_split_right (by omega), getElem_split_right (by omega), getElem_split_right (by omega)]
      simp only [show off + i₁ - (L.length + 1) = i₁ by omega,
        show off + i₁ + 1 - (L.length + 1) = i₁ + 1 by omega,
        show off + i₃ - (L.length + 1) = i₃ by omega,
        show off + i₄ - (L.length + 1) = i₄ by omega]
      exact ⟨h31, h12, h24⟩
    · intro r hr
      rcases fPermAux_eq_default_or_ascent L n with hd | ⟨i, hi, hasc, heq⟩
      · rw [hd]; exact hlt r (by simp [hr])
      · rw [heq]
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
        by_contra hge
        have hne : L[i + 1] ≠ R[j] := by
          rw [List.append_assoc, List.nodup_append] at hnd
          exact fun h => hnd.2.2 L[i + 1] (List.getElem_mem _) R[j] (List.mem_cons_of_mem _ (List.getElem_mem _)) h
        have hlt24 : L[i + 1]'hi < R[j]'hj := lt_of_le_of_ne (Nat.le_of_not_lt hge) hne
        apply hav i L.length (L.length + 1 + j) (by simp; omega) (by simp) (by simp; omega) (by omega) (by omega)
        rw [getElem_split_zero, getElem_split_left (by omega), getElem_split_left hi, getElem_split_right (by omega)]
        simp only [show L.length + 1 + j - (L.length + 1) = j by omega]
        exact ⟨hL_pos L[i] (List.getElem_mem _), hasc, hlt24⟩
  · rintro ⟨havL, havR, hbound⟩ i₁ i₃ i₄ h1 h3 h4 h13 h34 ⟨h31, h12, h24⟩
    by_cases h1L : i₁ + 1 < L.length
    · rw [getElem_split_left (by omega), getElem_split_left h1L] at h12
      by_cases h4L : i₄ < L.length
      · rw [getElem_split_left (by omega), getElem_split_left (by omega)] at h31
        rw [getElem_split_left h1L, getElem_split_left h4L] at h24
        exact havL i₁ i₃ i₄ h1L (by omega) h4L h13 h34 ⟨h31, h12, h24⟩
      · by_cases h40 : i₄ = L.length
        · subst h40
          rw [getElem_split_zero] at h24; omega
        · rw [getElem_split_left h1L, getElem_split_right (by omega)] at h24
          have hle := fPermAux_le_ascent L n i₁ h1L h12
          have hlt_r := hbound (R[i₄ - (L.length + 1)]'(by simp at h4; omega)) (List.getElem_mem _)
          omega
    · by_cases h10 : i₁ + 1 = L.length
      · have hzero : (L ++ [0] ++ R)[i₁ + 1]'h1 = 0 := by
          have := getElem_split_zero L R (by rw [← h10]; exact h1)
          simpa [h10] using this
        rw [hzero] at h12; omega
      · by_cases h1eq : i₁ = L.length
        · have hzero : (L ++ [0] ++ R)[i₁]'(by omega) = 0 := by
            have := getElem_split_zero L R (by rw [← h1eq]; omega)
            simpa [h1eq] using this
          rw [hzero] at h31; omega
        · set off := L.length + 1
          have hi1 : i₁ - off + 1 < R.length := by simp [off] at h1 ⊢; omega
          have hi3 : i₃ - off < R.length := by simp [off] at h3 ⊢; omega
          have hi4 : i₄ - off < R.length := by simp [off] at h4 ⊢; omega
          rw [getElem_split_right (by omega), getElem_split_right (by omega)] at h31
          rw [getElem_split_right (by omega), getElem_split_right (by omega)] at h12
          rw [getElem_split_right (by omega), getElem_split_right (by omega)] at h24
          have heq1 : i₁ + 1 - (L.length + 1) = i₁ - off + 1 := by omega
          simp only [heq1] at h12 h24
          exact havR (i₁ - off) (i₃ - off) (i₄ - off) hi1 hi3 hi4 (by omega) (by omega) ⟨h31, h12, h24⟩

-- Helper: CTree.mapLabels preserves isIncreasing when f is strictly monotone on labels
lemma CTree.mapLabels_isIncreasing_on {t : CTree} {f : ℕ → ℕ}
    (hinc : t.isIncreasing)
    (hmono : ∀ x ∈ t.labels, ∀ y ∈ t.labels, x < y → f x < f y) :
    (t.mapLabels f).isIncreasing := by
  cases t with
  | node v cs =>
    rw [CTree.mapLabels_node, CTree.isIncreasing_node]
    intro c' hc'
    rw [List.mem_map] at hc'; obtain ⟨c, hc, rfl⟩ := hc'
    have hcv := (CTree.isIncreasing_node v cs).1 hinc c hc
    have hv_mem : v ∈ (CTree.node v cs).labels := CTree.val_mem_labels _
    have hc_mem : ∀ x ∈ c.labels, x ∈ (CTree.node v cs).labels := fun x hx => by
      rw [CTree.labels_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, hx⟩)
    refine ⟨?_, ?_⟩
    · rw [CTree.mapLabels_val]
      exact hmono v hv_mem c.val (hc_mem c.val c.val_mem_labels) hcv.1
    · have _ := sizeOf_lt_node (v := v) hc
      exact CTree.mapLabels_isIncreasing_on hcv.2 (fun x hx y hy => hmono x (hc_mem x hx) y (hc_mem y hy))
termination_by sizeOf t

lemma CTree.mapLabels_pairwise_leaves {t : CTree} {f : ℕ → ℕ}
    (hpw : t.leaves.Pairwise (· < ·))
    (hmono : ∀ x ∈ t.leaves, ∀ y ∈ t.leaves, x < y → f x < f y) :
    (t.mapLabels f).leaves.Pairwise (· < ·) := by
  rw [CTree.mapLabels_leaves, List.pairwise_map]
  exact hpw.imp_of_mem (fun {x y} hx hy hxy => hmono x hx y hy hxy)

lemma CTree.leaves_subset_labels (t : CTree) : ∀ x ∈ t.leaves, x ∈ t.labels := by
  cases t with
  | node v cs =>
    cases cs with
    | nil => intro x hx; simpa [CTree.leaves_node_nil, CTree.labels_node] using hx
    | cons c rest =>
      intro x hx
      rw [CTree.leaves_node_cons, List.mem_flatMap] at hx
      obtain ⟨c', hc', hxc'⟩ := hx
      have _ := sizeOf_lt_node (v := v) hc'
      rw [CTree.labels_node]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c', hc', CTree.leaves_subset_labels c' x hxc'⟩)
termination_by sizeOf t

lemma CTree.mapLabels_id_on {t : CTree} {f : ℕ → ℕ} (hf : ∀ x ∈ t.labels, f x = x) :
    t.mapLabels f = t := by
  cases t with
  | node v cs =>
    rw [CTree.mapLabels_node]
    have hv : f v = v := hf v (CTree.val_mem_labels _)
    rw [hv]
    congr 1
    conv_rhs => rw [← List.map_id cs]
    apply List.map_congr_left
    intro c hc
    have _ := sizeOf_lt_node (v := v) hc
    exact CTree.mapLabels_id_on (fun x hx => hf x (by
      rw [CTree.labels_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hc, hx⟩)))
termination_by sizeOf t

-- The Beaton-Britt bijection Psi : Av(23-1-4) -> CallanTree
noncomputable def Psi (l : List ℕ) : CTree :=
  if h0 : l.length = 0 then CTree.node 0 []
  else
    let idx := l.idxOf 0
    let L := l.take idx
    let R := l.drop (idx + 1)
    if hlt : L.length < l.length ∧ R.length < l.length then
      let V := Psi (L.map (std L.toFinset))
      let U := thetaN R.length (Psi (R.map (std R.toFinset)))
      let U' := U.mapLabels (fun x => if x = 0 then 0 else unstd R.toFinset (x - 1))
      let V' := V.mapLabels (fun x => if x < L.length then unstd L.toFinset x else l.length)
      CTree.node 0 (U'.children ++ [V'])
    else CTree.node 0 []
termination_by l.length
decreasing_by
  · simp only [List.length_map]; exact hlt.1
  · simp only [List.length_map]; exact hlt.2

def Av2314Set (n : ℕ) : Set (List ℕ) :=
  {l : List ℕ | l.Perm (List.range n) ∧ Av2314List l}

lemma Psi_nil : Psi [] = CTree.node 0 [] := by
  rw [Psi]; simp

lemma Psi_split_zero {L R : List ℕ} (h0L : 0 ∉ L) :
    Psi (L ++ [0] ++ R) =
      let n := (L ++ [0] ++ R).length
      let V := Psi (L.map (std L.toFinset))
      let U := thetaN R.length (Psi (R.map (std R.toFinset)))
      let U' := U.mapLabels (fun x => if x = 0 then 0 else unstd R.toFinset (x - 1))
      let V' := V.mapLabels (fun x => if x < L.length then unstd L.toFinset x else n)
      CTree.node 0 (U'.children ++ [V']) := by
  rw [Psi]
  have hne : (L ++ [0] ++ R).length ≠ 0 := by simp
  rw [dif_neg hne]
  have hidx : (L ++ [0] ++ R).idxOf 0 = L.length := by
    rw [List.append_assoc, List.idxOf_append_of_notMem h0L]
    simp
  have htk : (L ++ [0] ++ R).take L.length = L := by
    rw [List.append_assoc]; exact List.take_left
  have hdp : (L ++ [0] ++ R).drop (L.length + 1) = R := by
    have hlen : (L ++ [0]).length = L.length + 1 := by simp
    rw [← hlen]; exact List.drop_left
  have hlt : L.length < (L ++ [0] ++ R).length ∧ R.length < (L ++ [0] ++ R).length := by
    simp; omega
  simp only [hidx, htk, hdp, dif_pos hlt]

lemma list_split_zero_of_perm {l : List ℕ} {n : ℕ} (hp : l.Perm (List.range (n + 1))) :
    ∃ L R : List ℕ, l = L ++ [0] ++ R ∧ 0 ∉ L ∧ 0 ∉ R := by
  have h0 : 0 ∈ l := hp.mem_iff.2 (List.mem_range.2 (Nat.zero_lt_succ n))
  obtain ⟨L, R, rfl⟩ := List.append_of_mem h0
  have hnd := hp.nodup_iff.2 List.nodup_range
  rw [List.nodup_append] at hnd
  have hnd2 := List.nodup_cons.1 hnd.2.1
  refine ⟨L, R, by simp, fun h => hnd.2.2 0 h 0 List.mem_cons_self rfl, hnd2.1⟩

-- Helper: CTree.labels of node 0 (U'.children ++ [V'])
lemma CTree.labels_join (U' V' : CTree) (hU0 : U'.val = 0) :
    (CTree.node 0 (U'.children ++ [V'])).labels = U'.labels ++ V'.labels := by
  cases U' with | node v cs =>
  simp only [CTree.val] at hU0; subst hU0
  simp [CTree.labels_node, CTree.children, List.flatMap_append]

lemma CTree.leaves_join (U' V' : CTree) :
    (CTree.node 0 (U'.children ++ [V'])).leaves =
      (if U'.children = [] then [] else U'.leaves) ++ V'.leaves := by
  cases U' with | node v cs =>
  cases cs with
  | nil => simp [CTree.children, CTree.leaves_node_cons]
  | cons c rest =>
    simp [CTree.children, CTree.leaves_node_cons, List.flatMap_append]

-- Main strong induction proving Psi is a bijection Av2314Set n <-> CallanTree n with f = fPerm and par = headD 0 + 1
lemma Psi_main (n : ℕ) :
    (∀ l ∈ Av2314Set n, (Psi l).isCallan n ∧
      (1 ≤ n → (Psi l).f = fPerm l ∧ (Psi l).par = l.headD 0 + 1)) ∧
    Set.InjOn Psi (Av2314Set n) ∧
    Set.SurjOn Psi (Av2314Set n) {t | t.isCallan n} := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hAv0 : Av2314Set 0 = {[]} := by
        ext l; simp only [Av2314Set, Set.mem_setOf_eq, Set.mem_singleton_iff, List.range_zero, List.perm_nil]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, fun _ _ _ h1 => by simp at h1⟩
      have hC0 : {t : CTree | t.isCallan 0} = {CTree.node 0 []} := by
        ext t; exact CTree.isCallan_zero_iff t
      rw [hAv0, hC0]
      refine ⟨?_, ?_, ?_⟩
      · intro l hl; rw [Set.mem_singleton_iff] at hl; subst hl
        rw [Psi_nil]; exact ⟨(CTree.isCallan_zero_iff _).2 rfl, fun h => by omega⟩
      · intro l₁ h₁ l₂ h₂ _; rw [Set.mem_singleton_iff] at h₁ h₂; rw [h₁, h₂]
      · intro t ht; rw [Set.mem_singleton_iff] at ht; subst ht
        exact ⟨[], Set.mem_singleton _, Psi_nil⟩
    | succ n =>
      -- Step 1: Props
      have hprops : ∀ l ∈ Av2314Set (n + 1), (Psi l).isCallan (n + 1) ∧
          (1 ≤ n + 1 → (Psi l).f = fPerm l ∧ (Psi l).par = l.headD 0 + 1) := by
        intro l ⟨hp, hav⟩
        obtain ⟨L, R, rfl, h0L, h0R⟩ := list_split_zero_of_perm hp
        rw [Psi_split_zero h0L]; dsimp only
        have hlen_eq : (L ++ [0] ++ R).length = n + 1 := hp.length_eq.trans List.length_range
        have hnd := hp.nodup_iff.2 List.nodup_range
        have hlt_all : ∀ x ∈ L ++ [0] ++ R, x < n + 1 := fun x hx => List.mem_range.1 (hp.mem_iff.1 hx)
        rw [List.append_assoc, List.nodup_append] at hnd
        have hndL : L.Nodup := hnd.1
        have hndR : R.Nodup := (List.nodup_cons.1 hnd.2.1).2
        have hdisj : Disjoint L.toFinset R.toFinset := by
          rw [Finset.disjoint_left]; intro x hxL hxR
          exact hnd.2.2 x (List.mem_toFinset.1 hxL) x (List.mem_cons_of_mem _ (List.mem_toFinset.1 hxR)) rfl
        have hL_pos : ∀ x ∈ L, 0 < x := fun x hx => Nat.pos_of_ne_zero (fun h => h0L (h ▸ hx))
        have hR_pos : ∀ x ∈ R, 0 < x := fun x hx => Nat.pos_of_ne_zero (fun h => h0R (h ▸ hx))
        have hL_card : L.toFinset.card = L.length := List.toFinset_card_of_nodup hndL
        have hR_card : R.toFinset.card = R.length := List.toFinset_card_of_nodup hndR
        have hL_lt : L.length < n + 1 := by simp at hlen_eq; omega
        have hR_lt : R.length < n + 1 := by simp at hlen_eq; omega
        obtain ⟨havL, havR, hbound⟩ := (av2314_split_zero hp).1 hav
        set Lbar := L.map (std L.toFinset)
        set Rbar := R.map (std R.toFinset)
        have hLbar_in : Lbar ∈ Av2314Set L.length :=
          ⟨map_std_perm_range hndL, (av2314_map_order (fun x hx y hy =>
            std_lt_iff (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hy))).2 havL⟩
        have hRbar_in : Rbar ∈ Av2314Set R.length :=
          ⟨map_std_perm_range hndR, (av2314_map_order (fun x hx y hy =>
            std_lt_iff (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hy))).2 havR⟩
        set V := Psi Lbar
        set U := thetaN R.length (Psi Rbar)
        obtain ⟨hV_c, hV_fp⟩ := (ih L.length hL_lt).1 Lbar hLbar_in
        obtain ⟨hU0_c, hU0_fp⟩ := (ih R.length hR_lt).1 Rbar hRbar_in
        obtain ⟨hU_c, _, hU_f⟩ := thetaN_props R.length (Psi Rbar) hU0_c
        change V.isCallan L.length at hV_c
        change U.isCallan R.length at hU_c
        set fU : ℕ → ℕ := fun x => if x = 0 then 0 else unstd R.toFinset (x - 1)
        set fV : ℕ → ℕ := fun x => if x < L.length then unstd L.toFinset x else (L ++ [0] ++ R).length
        set U' := U.mapLabels fU
        set V' := V.mapLabels fV
        have hfU_mono : ∀ x ∈ U.labels, ∀ y ∈ U.labels, x < y → fU x < fU y := by
          intro x hx y hy hxy
          have hxle : x ≤ R.length := by have := List.mem_range.1 (hU_c.2.1.mem_iff.1 hx); omega
          have hyle : y ≤ R.length := by have := List.mem_range.1 (hU_c.2.1.mem_iff.1 hy); omega
          simp only [fU]
          split_ifs with hx0 hy0
          · omega
          · exact hR_pos _ (List.mem_toFinset.1 (unstd_mem (by rw [hR_card]; omega)))
          · omega
          · exact (unstd_lt_iff (by rw [hR_card]; omega) (by rw [hR_card]; omega)).2 (by omega)
        have hfV_mono : ∀ x ∈ V.labels, ∀ y ∈ V.labels, x < y → fV x < fV y := by
          intro x hx y hy hxy
          have hxle : x ≤ L.length := by have := List.mem_range.1 (hV_c.2.1.mem_iff.1 hx); omega
          have hyle : y ≤ L.length := by have := List.mem_range.1 (hV_c.2.1.mem_iff.1 hy); omega
          simp only [fV]
          split_ifs with hxl hyl
          · exact (unstd_lt_iff (by rw [hL_card]; omega) (by rw [hL_card]; omega)).2 hxy
          · rw [hlen_eq]; exact hlt_all _ (by simp [List.mem_toFinset.1 (unstd_mem (by rw [hL_card]; omega))])
          · omega
          · omega
        have hU'_val : U'.val = 0 := by rw [CTree.mapLabels_val, hU_c.1]; rfl
        have hV'_pos : 0 < V'.val := by
          rw [CTree.mapLabels_val, hV_c.1]; simp only [fV]
          split_ifs with h0
          · exact hL_pos _ (List.mem_toFinset.1 (unstd_mem (by rw [hL_card]; omega)))
          · rw [hlen_eq]; omega
        have hU'_inc : U'.isIncreasing := CTree.mapLabels_isIncreasing_on hU_c.2.2.1 hfU_mono
        have hV'_inc : V'.isIncreasing := CTree.mapLabels_isIncreasing_on hV_c.2.2.1 hfV_mono
        -- Compute fV V.f = fPermAux L (n + 1)
        have hfV_f : fV V.f = fPermAux L (n + 1) := by
          by_cases hL_nil : L = []
          · have hV0 : V = CTree.node 0 [] := (CTree.isCallan_zero_iff V).1 (by rw [hL_nil] at hV_c; exact hV_c)
            simp [fV, hV0, CTree.f, CTree.leaves_node_nil, hL_nil, fPermAux]; simp [hL_nil] at hlen_eq; omega
          · have hL_pos_len : 1 ≤ L.length := List.length_pos_iff.2 hL_nil
            have hVf : V.f = fPerm Lbar := (hV_fp hL_pos_len).1
            rw [hVf, fPerm]
            have hLbar_len : Lbar.length = L.length := by simp [Lbar]
            rw [hLbar_len]
            have hmap_eq : Lbar.map fV = L := by
              have : Lbar.map fV = Lbar.map (unstd L.toFinset) := by
                apply List.map_congr_left
                intro k hk
                have hkl : k < L.length := List.mem_range.1 ((map_std_perm_range hndL).mem_iff.1 hk)
                simp [fV, hkl]
              rw [this]; exact map_unstd_std
            have hfd : fV L.length = n + 1 := by simp only [fV, lt_irrefl, ↓reduceIte, hlen_eq]
            have hord := fPermAux_map_order (l := Lbar) (f := fV) (d := L.length)
              (fun x hx => List.mem_range.1 ((map_std_perm_range hndL).mem_iff.1 hx))
              (fun x hx y hy => by
                have hxl := List.mem_range.1 ((map_std_perm_range hndL).mem_iff.1 hx)
                have hyl := List.mem_range.1 ((map_std_perm_range hndL).mem_iff.1 hy)
                simp only [fV, if_pos hxl, if_pos hyl]
                exact unstd_lt_iff (by rw [hL_card]; omega) (by rw [hL_card]; omega))
              (fun x hx => by
                have hxl := List.mem_range.1 ((map_std_perm_range hndL).mem_iff.1 hx)
                simp only [fV, if_pos hxl, lt_irrefl, ↓reduceIte, hlen_eq]
                exact hlt_all _ (by simp [List.mem_toFinset.1 (unstd_mem (by rw [hL_card]; omega))]))
            rw [hmap_eq, hfd] at hord; exact hord.symm
        have hV'_f : V'.f = fPermAux L (n + 1) := by
          rw [← hfV_f]
          have hne := V.leaves_nonempty
          cases hlv : V.leaves with
          | nil => exact absurd hlv hne
          | cons hd tl =>
            simp [V', CTree.f, CTree.mapLabels_leaves, hlv]
        -- Build isCallan (n + 1) for T = node 0 (U'.children ++ [V'])
        have hT_callan : (CTree.node 0 (U'.children ++ [V'])).isCallan (n + 1) := by
          refine ⟨rfl, ?_, ?_, ?_⟩
          · -- labels Perm range (n + 2)
            rw [CTree.labels_join U' V' hU'_val, list_perm_range_iff]
            have hU_nd := CTree.nodup_labels_of_isCallan hU_c
            have hV_nd := CTree.nodup_labels_of_isCallan hV_c
            have hU'_nd : U'.labels.Nodup := by
              rw [CTree.mapLabels_labels, List.nodup_map_iff_inj_on hU_nd]
              intro x hx y hy hxy
              rcases lt_trichotomy x y with h | h | h
              · exact absurd hxy (ne_of_lt (hfU_mono x hx y hy h))
              · exact h
              · exact absurd hxy (ne_of_gt (hfU_mono y hy x hx h))
            have hV'_nd : V'.labels.Nodup := by
              rw [CTree.mapLabels_labels, List.nodup_map_iff_inj_on hV_nd]
              intro x hx y hy hxy
              rcases lt_trichotomy x y with h | h | h
              · exact absurd hxy (ne_of_lt (hfV_mono x hx y hy h))
              · exact h
              · exact absurd hxy (ne_of_gt (hfV_mono y hy x hx h))
            have hU'_mem : ∀ z, z ∈ U'.labels → z = 0 ∨ z ∈ R.toFinset := by
              intro z hz
              rw [CTree.mapLabels_labels, List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz
              have hxle : x ≤ R.length := by have := List.mem_range.1 (hU_c.2.1.mem_iff.1 hx); omega
              simp only [fU]; split_ifs with hx0
              · left; rfl
              · right; exact unstd_mem (by rw [hR_card]; omega)
            have hV'_mem : ∀ z, z ∈ V'.labels → z = n + 1 ∨ z ∈ L.toFinset := by
              intro z hz
              rw [CTree.mapLabels_labels, List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz
              have hxle : x ≤ L.length := by have := List.mem_range.1 (hV_c.2.1.mem_iff.1 hx); omega
              simp only [fV]; split_ifs with hxl
              · right; exact unstd_mem (by rw [hL_card]; omega)
              · left; exact hlen_eq
            refine ⟨?_, ?_, ?_⟩
            · rw [List.nodup_append]
              refine ⟨hU'_nd, hV'_nd, fun a ha b hb hab => ?_⟩
              subst hab
              rcases hU'_mem a ha with rfl | haR
              · rcases hV'_mem 0 hb with h0 | h0
                · omega
                · exact h0L (List.mem_toFinset.1 h0)
              · rcases hV'_mem a hb with h1 | haL
                · have := hlt_all a (by simp [List.mem_toFinset.1 haR]); omega
                · exact Finset.disjoint_left.1 hdisj haL haR
            · rw [List.length_append, CTree.mapLabels_labels, CTree.mapLabels_labels,
                List.length_map, List.length_map, hU_c.2.1.length_eq, hV_c.2.1.length_eq,
                List.length_range, List.length_range]
              simp at hlen_eq; omega
            · intro z hz
              rw [List.mem_append] at hz
              rcases hz with hzU | hzV
              · rcases hU'_mem z hzU with rfl | hzR
                · omega
                · have := hlt_all z (by simp [List.mem_toFinset.1 hzR]); omega
              · rcases hV'_mem z hzV with rfl | hzL
                · omega
                · have := hlt_all z (by simp [List.mem_toFinset.1 hzL]); omega
          · -- isIncreasing
            rw [CTree.isIncreasing_node]
            intro c hc
            rw [List.mem_append, List.mem_singleton] at hc
            rcases hc with hcU | rfl
            · cases hU' : U' with | node vu csu =>
              rw [hU'] at hU'_val hU'_inc hcU
              simp only [CTree.val] at hU'_val; subst hU'_val
              exact (CTree.isIncreasing_node 0 csu).1 hU'_inc c hcU
            · exact ⟨hV'_pos, hV'_inc⟩
          · -- leaves pairwise <
            rw [CTree.leaves_join]
            have hV'_pw : V'.leaves.Pairwise (· < ·) :=
              CTree.mapLabels_pairwise_leaves hV_c.2.2.2 (fun x hx y hy =>
                hfV_mono x (V.leaves_subset_labels x hx) y (V.leaves_subset_labels y hy))
            split_ifs with hU'_nil
            · simpa using hV'_pw
            · have hU'_pw : U'.leaves.Pairwise (· < ·) :=
                CTree.mapLabels_pairwise_leaves hU_c.2.2.2 (fun x hx y hy =>
                  hfU_mono x (U.leaves_subset_labels x hx) y (U.leaves_subset_labels y hy))
              rw [List.pairwise_append]
              refine ⟨hU'_pw, hV'_pw, fun a ha b hb => ?_⟩
              have ha_mem : a ∈ R.toFinset := by
                have haL := U'.leaves_subset_labels a ha
                rw [CTree.mapLabels_labels, List.mem_map] at haL; obtain ⟨x, hx, rfl⟩ := haL
                have hxne0 : x ≠ 0 := by
                  intro hx0; subst hx0
                  have h0_leaf : 0 ∈ U.leaves := by
                    rw [CTree.mapLabels_leaves, List.mem_map] at ha
                    obtain ⟨y, hy, hy0⟩ := ha
                    have : y = 0 := by
                      by_contra hyn0
                      simp only [fU, if_neg hyn0] at hy0
                      have hyle : y ≤ R.length := by have := List.mem_range.1 (hU_c.2.1.mem_iff.1 (U.leaves_subset_labels y hy)); omega
                      have hpos := hR_pos _ (List.mem_toFinset.1 (unstd_mem (s := R.toFinset) (k := y - 1) (by rw [hR_card]; omega)))
                      simp only [fU, ↓reduceIte] at hy0; rw [hy0] at hpos; omega
                    rwa [← this]
                  cases hUeq : U with | node vu csu =>
                  rw [hUeq] at hU_c h0_leaf
                  have hvu : vu = 0 := hU_c.1; subst hvu
                  cases csu with
                  | nil => simp [U', hUeq, CTree.mapLabels_node, CTree.children] at hU'_nil
                  | cons c rest =>
                    rw [CTree.leaves_node_cons, List.mem_flatMap] at h0_leaf
                    obtain ⟨c', hc', h0c'⟩ := h0_leaf
                    have hcv := (CTree.isIncreasing_node 0 (c :: rest)).1 hU_c.2.2.1 c' hc'
                    have h0_lab := c'.leaves_subset_labels 0 h0c'
                    rcases CTree.isIncreasing_val_lt c' hcv.2 0 h0_lab with h | h <;> omega
                simp only [fU, if_neg hxne0]
                have hxle : x ≤ R.length := by have := List.mem_range.1 (hU_c.2.1.mem_iff.1 hx); omega
                exact unstd_mem (by rw [hR_card]; omega)
              have hb_ge : V'.f ≤ b := by
                cases hlv : V'.leaves with
                | nil => exact absurd hlv (V'.leaves_nonempty)
                | cons hd tl =>
                  rw [hlv] at hb hV'_pw
                  have hhd : V'.f = hd := by simp [CTree.f, hlv]
                  rw [hhd]
                  rcases List.mem_cons.1 hb with rfl | hb'
                  · exact le_refl _
                  · exact le_of_lt ((List.pairwise_cons.1 hV'_pw).1 b hb')
              have hab := hbound a (List.mem_toFinset.1 ha_mem)
              rw [hV'_f] at hb_ge; omega
        refine ⟨hT_callan, fun _ => ⟨?_, ?_⟩⟩
        · -- f = fPerm (L ++ [0] ++ R)
          rw [fPerm, hlen_eq]
          cases hR_eq : R with
          | nil =>
            have hU0 : U = CTree.node 0 [] := (CTree.isCallan_zero_iff U).1 (by rw [hR_eq, List.length_nil] at hU_c; exact hU_c)
            have hU'_nil : U'.children = [] := by simp [U', hU0, CTree.mapLabels_node, CTree.children]
            have hfT : (CTree.node 0 (U'.children ++ [V'])).f = V'.f := by
              simp [CTree.f, hU'_nil, CTree.leaves_node_cons]
            rw [hfT, hV'_f, List.append_nil, fPermAux_append_zero_nil L (n + 1) hL_pos]
          | cons rHd rTl =>
            have hR_pos_len : 1 ≤ R.length := by simp [hR_eq]
            have hU_ne : U'.children ≠ [] := by
              intro hemp
              cases hUeq : U with | node vu csu =>
              have hcsu : csu = [] := by simp [U', hUeq, CTree.mapLabels_node, CTree.children] at hemp; exact hemp
              subst hcsu; rw [hUeq] at hU_c
              have := hU_c.2.1.length_eq; simp [CTree.labels_node, hR_eq] at this
            have hfT : (CTree.node 0 (U'.children ++ [V'])).f = U'.f := by
              rw [CTree.f, CTree.leaves_join, if_neg hU_ne]
              cases hlv : U'.leaves with
              | nil => exact absurd hlv U'.leaves_nonempty
              | cons hd tl => simp [CTree.f, hlv]
            rw [hfT]
            have hU'_f : U'.f = fU U.f := by
              cases hlv : U.leaves with
              | nil => exact absurd hlv U.leaves_nonempty
              | cons hd tl => simp [U', CTree.f, CTree.mapLabels_leaves, hlv]
            rw [hU'_f]
            have hUf_eq : U.f = (Psi Rbar).g := hU_f hR_pos_len
            obtain ⟨hU0_f, hU0_par⟩ := hU0_fp hR_pos_len
            have hU0_g : (Psi Rbar).g = min (Rbar.headD 0 + 1) (fPerm Rbar + 1) := by
              simp only [CTree.g, hU0_par, hU0_f]
            have hUf_pos : 1 ≤ U.f := by
              rw [hUf_eq, hU0_g]; omega
            rw [hUf_eq, hU0_g]
            simp only [fU, if_neg (by omega : ¬ min (Rbar.headD 0 + 1) (fPerm Rbar + 1) = 0)]
            have hsub_min : min (Rbar.headD 0 + 1) (fPerm Rbar + 1) - 1 = min (Rbar.headD 0) (fPerm Rbar) := by omega
            rw [hsub_min]
            -- Now compute unstd R.toFinset (min (Rbar.headD 0) (fPerm Rbar))
            have hrHd_mem : rHd ∈ R.toFinset := by simp [hR_eq]
            have hRbar_hd : Rbar.headD 0 = std R.toFinset rHd := by simp [Rbar, hR_eq]
            have hfR_eq : fPermAux R (n + 1) = if fPerm Rbar < R.length then unstd R.toFinset (fPerm Rbar) else n + 1 := by
              set fR' : ℕ → ℕ := fun x => if x < R.length then unstd R.toFinset x else n + 1
              have hmapR : Rbar.map fR' = R := by
                have : Rbar.map fR' = Rbar.map (unstd R.toFinset) := by
                  apply List.map_congr_left; intro k hk
                  have hkl := List.mem_range.1 ((map_std_perm_range hndR).mem_iff.1 hk)
                  simp [fR', hkl]
                rw [this]; exact map_unstd_std
              have hRbar_len : Rbar.length = R.length := by simp [Rbar]
              have hfd : fR' R.length = n + 1 := by simp only [fR', lt_irrefl, ↓reduceIte]
              have hord := fPermAux_map_order (l := Rbar) (f := fR') (d := R.length)
                (fun x hx => List.mem_range.1 ((map_std_perm_range hndR).mem_iff.1 hx))
                (fun x hx y hy => by
                  have hxl := List.mem_range.1 ((map_std_perm_range hndR).mem_iff.1 hx)
                  have hyl := List.mem_range.1 ((map_std_perm_range hndR).mem_iff.1 hy)
                  simp only [fR', if_pos hxl, if_pos hyl]
                  exact unstd_lt_iff (by rw [hR_card]; omega) (by rw [hR_card]; omega))
                (fun x hx => by
                  have hxl := List.mem_range.1 ((map_std_perm_range hndR).mem_iff.1 hx)
                  simp only [fR', if_pos hxl, lt_irrefl, ↓reduceIte]
                  exact hlt_all _ (by simp [List.mem_toFinset.1 (unstd_mem (by rw [hR_card]; omega))]))
              rw [hmapR, hfd] at hord
              simpa [fPerm, hRbar_len, fR'] using hord
            have hfPerm_total : fPermAux (L ++ [0] ++ (rHd :: rTl)) (n + 1) =
                min rHd (fPermAux (rHd :: rTl) (n + 1)) := by
              rw [fPermAux_append_zero_cons L rHd rTl (n + 1) hL_pos (hR_pos rHd (by simp [hR_eq]))]
              have hr_lt : rHd < fPermAux L (n + 1) := hbound rHd (by simp [hR_eq])
              have hle : min rHd (fPermAux (rHd :: rTl) (n + 1)) ≤ fPermAux L (n + 1) :=
                le_trans (min_le_left _ _) (le_of_lt hr_lt)
              rw [min_eq_right hle]
            rw [hfPerm_total, ← hR_eq, hfR_eq, hRbar_hd]
            have hstd_lt : std R.toFinset rHd < R.toFinset.card := std_lt hrHd_mem
            by_cases hlt_f : fPerm Rbar < R.length
            · rw [if_pos hlt_f]
              rcases le_total (std R.toFinset rHd) (fPerm Rbar) with hle | hle
              · rw [min_eq_left hle, unstd_std hrHd_mem]
                have h2 : rHd ≤ unstd R.toFinset (fPerm Rbar) := by
                  rw [← unstd_std hrHd_mem]
                  exact (unstd_le_iff hstd_lt (by rw [hR_card]; omega)).2 hle
                rw [min_eq_left h2]
              · rw [min_eq_right hle]
                have h2 : unstd R.toFinset (fPerm Rbar) ≤ rHd := by
                  rw [← unstd_std hrHd_mem]
                  exact (unstd_le_iff (by rw [hR_card]; omega) hstd_lt).2 hle
                rw [min_eq_right h2]
            · rw [if_neg hlt_f]
              have hle1 : std R.toFinset rHd ≤ fPerm Rbar := by rw [hR_card] at hstd_lt; omega
              rw [min_eq_left hle1, unstd_std hrHd_mem]
              have hr_lt : rHd < n + 1 := hlt_all rHd (by simp [hR_eq])
              rw [min_eq_left (le_of_lt hr_lt)]
        · -- par = (L ++ [0] ++ R).headD 0 + 1
          rw [CTree.par, CTree.rmParent_node_append]
          cases hL_eq : L with
          | nil =>
            have hV0 : V = CTree.node 0 [] := (CTree.isCallan_zero_iff V).1 (by rw [hL_eq] at hV_c; exact hV_c)
            have hV'_nil : V'.children.isEmpty = true := by simp [V', hV0, CTree.mapLabels_node, CTree.children]
            simp [hV'_nil]
          | cons lHd lTl =>
            have hL_pos_len : 1 ≤ L.length := by simp [hL_eq]
            have hV'_ne : ¬ V'.children.isEmpty := by
              intro hemp
              cases hVeq : V with | node vv csv =>
              have hcsv : csv = [] := by simp [V', hVeq, CTree.mapLabels_node, CTree.children] at hemp; exact hemp
              subst hcsv; rw [hVeq] at hV_c
              have := hV_c.2.1.length_eq; simp [CTree.labels_node, hL_eq] at this
            rw [if_neg hV'_ne, CTree.mapLabels_rmParent fV V]
            have hV_par : V.par = Lbar.headD 0 + 1 := (hV_fp hL_pos_len).2
            have hV_rm : V.rmParent = std L.toFinset lHd := by
              have hhd : Lbar.headD 0 = std L.toFinset lHd := by simp [Lbar, hL_eq]
              simp only [CTree.par, hhd] at hV_par; omega
            rw [hV_rm]
            have hlHd_mem : lHd ∈ L.toFinset := by simp [hL_eq]
            have hlt_s : std L.toFinset lHd < L.length := by rw [← hL_card]; exact std_lt hlHd_mem
            simp only [fV, if_pos hlt_s, unstd_std hlHd_mem, List.cons_append, List.headD_cons]
      -- Step 2: Injectivity
      have hinj : Set.InjOn Psi (Av2314Set (n + 1)) := by
        intro l₁ hl₁ l₂ hl₂ heq
        obtain ⟨L₁, R₁, rfl, h0L₁, h0R₁⟩ := list_split_zero_of_perm hl₁.1
        obtain ⟨L₂, R₂, rfl, h0L₂, h0R₂⟩ := list_split_zero_of_perm hl₂.1
        rw [Psi_split_zero h0L₁, Psi_split_zero h0L₂] at heq; dsimp only at heq
        simp only [CTree.node.injEq, true_and] at heq
        obtain ⟨hUc_eq, hV'_eq⟩ := List.append_inj' heq (by simp)
        simp only [List.cons.injEq, and_true] at hV'_eq
        have hlen₁ : (L₁ ++ [0] ++ R₁).length = n + 1 := hl₁.1.length_eq.trans List.length_range
        have hlen₂ : (L₂ ++ [0] ++ R₂).length = n + 1 := hl₂.1.length_eq.trans List.length_range
        have hnd₁ := hl₁.1.nodup_iff.2 List.nodup_range
        have hnd₂ := hl₂.1.nodup_iff.2 List.nodup_range
        rw [List.append_assoc, List.singleton_append, List.nodup_append] at hnd₁ hnd₂
        have hndL₁ := hnd₁.1; have hndR₁ := (List.nodup_cons.1 hnd₁.2.1).2
        have hndL₂ := hnd₂.1; have hndR₂ := (List.nodup_cons.1 hnd₂.2.1).2
        have hL₁_lt : L₁.length < n + 1 := by simp at hlen₁; omega
        have hR₁_lt : R₁.length < n + 1 := by simp at hlen₁; omega
        have hL₂_lt : L₂.length < n + 1 := by simp at hlen₂; omega
        have hR₂_lt : R₂.length < n + 1 := by simp at hlen₂; omega
        have hL₁_card := List.toFinset_card_of_nodup hndL₁
        have hR₁_card := List.toFinset_card_of_nodup hndR₁
        have hL₂_card := List.toFinset_card_of_nodup hndL₂
        have hR₂_card := List.toFinset_card_of_nodup hndR₂
        obtain ⟨havL₁, havR₁, _⟩ := (av2314_split_zero hl₁.1).1 hl₁.2
        obtain ⟨havL₂, havR₂, _⟩ := (av2314_split_zero hl₂.1).1 hl₂.2
        set Lbar₁ := L₁.map (std L₁.toFinset); set Rbar₁ := R₁.map (std R₁.toFinset)
        set Lbar₂ := L₂.map (std L₂.toFinset); set Rbar₂ := R₂.map (std R₂.toFinset)
        have hLbar₁_in : Lbar₁ ∈ Av2314Set L₁.length :=
          ⟨map_std_perm_range hndL₁, (av2314_map_order (fun x hx y hy =>
            std_lt_iff (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hy))).2 havL₁⟩
        have hRbar₁_in : Rbar₁ ∈ Av2314Set R₁.length :=
          ⟨map_std_perm_range hndR₁, (av2314_map_order (fun x hx y hy =>
            std_lt_iff (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hy))).2 havR₁⟩
        have hLbar₂_in : Lbar₂ ∈ Av2314Set L₂.length :=
          ⟨map_std_perm_range hndL₂, (av2314_map_order (fun x hx y hy =>
            std_lt_iff (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hy))).2 havL₂⟩
        have hRbar₂_in : Rbar₂ ∈ Av2314Set R₂.length :=
          ⟨map_std_perm_range hndR₂, (av2314_map_order (fun x hx y hy =>
            std_lt_iff (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hy))).2 havR₂⟩
        have hV₁_c := ((ih L₁.length hL₁_lt).1 Lbar₁ hLbar₁_in).1
        have hV₂_c := ((ih L₂.length hL₂_lt).1 Lbar₂ hLbar₂_in).1
        have hU0₁_c := ((ih R₁.length hR₁_lt).1 Rbar₁ hRbar₁_in).1
        have hU0₂_c := ((ih R₂.length hR₂_lt).1 Rbar₂ hRbar₂_in).1
        have hU₁_c := (thetaN_props R₁.length (Psi Rbar₁) hU0₁_c).1
        have hU₂_c := (thetaN_props R₂.length (Psi Rbar₂) hU0₂_c).1
        -- Recover L₁.toFinset = L₂.toFinset from V₁'.labels = V₂'.labels
        have hV'_lab := congrArg CTree.labels hV'_eq
        have hLset_eq : L₁.toFinset = L₂.toFinset := by
          ext z
          have hmem : ∀ (L R : List ℕ) (hLnd : L.Nodup) (hp : (L ++ [0] ++ R).Perm (List.range (n + 1)))
              (V : CTree) (hVc : V.isCallan L.length),
              (V.mapLabels (fun x => if x < L.length then unstd L.toFinset x else (L ++ [0] ++ R).length)).labels.toFinset =
              insert (n + 1) L.toFinset := by
            intro L R hLnd hp V hVc
            have hlc := List.toFinset_card_of_nodup hLnd
            have hln : (L ++ [0] ++ R).length = n + 1 := hp.length_eq.trans List.length_range
            ext y; simp only [Finset.mem_insert]
            rw [List.mem_toFinset, CTree.mapLabels_labels, List.mem_map]
            constructor
            · rintro ⟨x, hx, rfl⟩
              have hxle : x ≤ L.length := by have := List.mem_range.1 (hVc.2.1.mem_iff.1 hx); omega
              split_ifs with hxl
              · right; exact unstd_mem (by rw [hlc]; omega)
              · left; exact hln
            · rintro (rfl | hy)
              · exact ⟨L.length, hVc.2.1.mem_iff.2 (List.mem_range.2 (Nat.lt_succ_self _)), by simp only [lt_irrefl, ↓reduceIte, hln]⟩
              · have hyl : std L.toFinset y < L.length := by rw [← hlc]; exact std_lt hy
                exact ⟨std L.toFinset y, hVc.2.1.mem_iff.2 (List.mem_range.2 (by omega)),
                  by simp [hyl, unstd_std hy]⟩
          have h1 := hmem L₁ R₁ hndL₁ hl₁.1 (Psi Lbar₁) hV₁_c
          have h2 := hmem L₂ R₂ hndL₂ hl₂.1 (Psi Lbar₂) hV₂_c
          have hfeq := congrArg List.toFinset hV'_lab
          rw [h1, h2] at hfeq
          have hn1 : n + 1 ∉ L₁.toFinset := fun h => by
            have := List.mem_range.1 (hl₁.1.mem_iff.1 (List.mem_append_left R₁ (List.mem_append_left [0] (List.mem_toFinset.1 h)))); omega
          have hn2 : n + 1 ∉ L₂.toFinset := fun h => by
            have := List.mem_range.1 (hl₂.1.mem_iff.1 (List.mem_append_left R₂ (List.mem_append_left [0] (List.mem_toFinset.1 h)))); omega
          have h12 := congrArg (fun s => s.erase (n + 1)) hfeq
          simp only [Finset.erase_insert hn1, Finset.erase_insert hn2] at h12
          rw [h12]
        have hLlen_eq : L₁.length = L₂.length := by rw [← hL₁_card, ← hL₂_card, hLset_eq]
        -- Recover V₁ = V₂ by applying inverse mapLabels
        have hV_eq : Psi Lbar₁ = Psi Lbar₂ := by
          let invV : ℕ → ℕ := fun y => if y = n + 1 then L₁.length else std L₁.toFinset y
          have h1 := congrArg (CTree.mapLabels invV) hV'_eq
          rw [CTree.mapLabels_comp, CTree.mapLabels_comp] at h1
          have hid₁ : (Psi Lbar₁).mapLabels (invV ∘ fun x => if x < L₁.length then unstd L₁.toFinset x else (L₁ ++ [0] ++ R₁).length) = Psi Lbar₁ := by
            apply CTree.mapLabels_id_on
            intro x hx
            have hxle : x ≤ L₁.length := by have := List.mem_range.1 (hV₁_c.2.1.mem_iff.1 hx); omega
            simp only [Function.comp_def, invV]
            by_cases hxl : x < L₁.length
            · rw [if_pos hxl]
              have hm := unstd_mem (s := L₁.toFinset) (k := x) (by rw [hL₁_card]; omega)
              have hne : unstd L₁.toFinset x ≠ n + 1 := by
                have := List.mem_range.1 (hl₁.1.mem_iff.1 (List.mem_append_left R₁ (List.mem_append_left [0] (List.mem_toFinset.1 hm)))); omega
              rw [if_neg hne]; exact std_unstd (by rw [hL₁_card]; omega)
            · rw [if_neg hxl, hlen₁, if_pos rfl]; omega
          have hid₂ : (Psi Lbar₂).mapLabels (invV ∘ fun x => if x < L₂.length then unstd L₂.toFinset x else (L₂ ++ [0] ++ R₂).length) = Psi Lbar₂ := by
            apply CTree.mapLabels_id_on
            intro x hx
            have hxle : x ≤ L₂.length := by have := List.mem_range.1 (hV₂_c.2.1.mem_iff.1 hx); omega
            simp only [Function.comp_def, invV]
            by_cases hxl : x < L₂.length
            · rw [if_pos hxl]
              have hm := unstd_mem (s := L₂.toFinset) (k := x) (by rw [hL₂_card]; omega)
              have hne : unstd L₂.toFinset x ≠ n + 1 := by
                have := List.mem_range.1 (hl₂.1.mem_iff.1 (List.mem_append_left R₂ (List.mem_append_left [0] (List.mem_toFinset.1 hm)))); omega
              rw [if_neg hne, hLset_eq]; exact std_unstd (by rw [hL₂_card]; omega)
            · rw [if_neg hxl, hlen₂, if_pos rfl]; omega
          rw [hid₁, hid₂] at h1; exact h1
        have hLbar_eq : Lbar₁ = Lbar₂ :=
          (ih L₁.length hL₁_lt).2.1 hLbar₁_in (hLlen_eq ▸ hLbar₂_in) hV_eq
        have hL_eq : L₁ = L₂ := by
          have := congrArg (List.map (unstd L₁.toFinset)) hLbar_eq
          rw [map_unstd_std] at this
          rw [hLset_eq, map_unstd_std] at this
          exact this
        -- Similarly recover R₁ = R₂ from U₁' = U₂'
        have hU'_eq : (thetaN R₁.length (Psi Rbar₁)).mapLabels (fun x => if x = 0 then 0 else unstd R₁.toFinset (x - 1)) =
            (thetaN R₂.length (Psi Rbar₂)).mapLabels (fun x => if x = 0 then 0 else unstd R₂.toFinset (x - 1)) := by
          have h1 : ((thetaN R₁.length (Psi Rbar₁)).mapLabels (fun x => if x = 0 then 0 else unstd R₁.toFinset (x - 1))).val = 0 := by
            rw [CTree.mapLabels_val, hU₁_c.1]; rfl
          have h2 : ((thetaN R₂.length (Psi Rbar₂)).mapLabels (fun x => if x = 0 then 0 else unstd R₂.toFinset (x - 1))).val = 0 := by
            rw [CTree.mapLabels_val, hU₂_c.1]; rfl
          cases hA : (thetaN R₁.length (Psi Rbar₁)).mapLabels (fun x => if x = 0 then 0 else unstd R₁.toFinset (x - 1)) with
          | node v₁ cs₁ =>
          cases hB : (thetaN R₂.length (Psi Rbar₂)).mapLabels (fun x => if x = 0 then 0 else unstd R₂.toFinset (x - 1)) with
          | node v₂ cs₂ =>
          rw [hA] at h1 hUc_eq; rw [hB] at h2 hUc_eq
          simp only [CTree.val] at h1 h2; simp only [CTree.children] at hUc_eq
          rw [h1, h2, hUc_eq]
        have hRset_eq : R₁.toFinset = R₂.toFinset := by
          have hmem : ∀ (L R : List ℕ) (hRnd : R.Nodup) (h0R : 0 ∉ R) (U : CTree) (hUc : U.isCallan R.length),
              (U.mapLabels (fun x => if x = 0 then 0 else unstd R.toFinset (x - 1))).labels.toFinset =
              insert 0 R.toFinset := by
            intro L R hRnd h0R U hUc
            have hrc := List.toFinset_card_of_nodup hRnd
            ext y; simp only [Finset.mem_insert]
            rw [List.mem_toFinset, CTree.mapLabels_labels, List.mem_map]
            constructor
            · rintro ⟨x, hx, rfl⟩
              have hxle : x ≤ R.length := by have := List.mem_range.1 (hUc.2.1.mem_iff.1 hx); omega
              split_ifs with hx0
              · left; rfl
              · right; exact unstd_mem (by rw [hrc]; omega)
            · rintro (rfl | hy)
              · exact ⟨0, hUc.2.1.mem_iff.2 (List.mem_range.2 (Nat.zero_lt_succ _)), by simp⟩
              · have hyr : std R.toFinset y < R.length := by rw [← hrc]; exact std_lt hy
                exact ⟨std R.toFinset y + 1,
                  hUc.2.1.mem_iff.2 (List.mem_range.2 (by omega)),
                  by simp [unstd_std hy]⟩
          have h1 := hmem L₁ R₁ hndR₁ h0R₁ _ hU₁_c
          have h2 := hmem L₂ R₂ hndR₂ h0R₂ _ hU₂_c
          have hfeq := congrArg (fun t => t.labels.toFinset) hU'_eq
          rw [h1, h2] at hfeq
          have hz1 : 0 ∉ R₁.toFinset := fun h => h0R₁ (List.mem_toFinset.1 h)
          have hz2 : 0 ∉ R₂.toFinset := fun h => h0R₂ (List.mem_toFinset.1 h)
          have h12 := congrArg (fun s => s.erase 0) hfeq
          simp only [Finset.erase_insert hz1, Finset.erase_insert hz2] at h12
          exact h12
        have hRlen_eq : R₁.length = R₂.length := by rw [← hR₁_card, ← hR₂_card, hRset_eq]
        have hU_eq : thetaN R₁.length (Psi Rbar₁) = thetaN R₂.length (Psi Rbar₂) := by
          let invU : ℕ → ℕ := fun y => if y = 0 then 0 else std R₁.toFinset y + 1
          have h1 := congrArg (CTree.mapLabels invU) hU'_eq
          rw [CTree.mapLabels_comp, CTree.mapLabels_comp] at h1
          have hid₁ : (thetaN R₁.length (Psi Rbar₁)).mapLabels (invU ∘ fun x => if x = 0 then 0 else unstd R₁.toFinset (x - 1)) = thetaN R₁.length (Psi Rbar₁) := by
            apply CTree.mapLabels_id_on
            intro x hx
            have hxle : x ≤ R₁.length := by have := List.mem_range.1 (hU₁_c.2.1.mem_iff.1 hx); omega
            simp only [Function.comp_def, invU]
            by_cases hx0 : x = 0
            · simp [hx0]
            · rw [if_neg hx0]
              have hm := unstd_mem (s := R₁.toFinset) (k := x - 1) (by rw [hR₁_card]; omega)
              have hne0 : unstd R₁.toFinset (x - 1) ≠ 0 := fun h => h0R₁ (List.mem_toFinset.1 (h ▸ hm))
              rw [if_neg hne0, std_unstd (by rw [hR₁_card]; omega)]; omega
          have hid₂ : (thetaN R₂.length (Psi Rbar₂)).mapLabels (invU ∘ fun x => if x = 0 then 0 else unstd R₂.toFinset (x - 1)) = thetaN R₂.length (Psi Rbar₂) := by
            apply CTree.mapLabels_id_on
            intro x hx
            have hxle : x ≤ R₂.length := by have := List.mem_range.1 (hU₂_c.2.1.mem_iff.1 hx); omega
            simp only [Function.comp_def, invU]
            by_cases hx0 : x = 0
            · simp [hx0]
            · rw [if_neg hx0]
              have hm := unstd_mem (s := R₂.toFinset) (k := x - 1) (by rw [hR₂_card]; omega)
              have hne0 : unstd R₂.toFinset (x - 1) ≠ 0 := fun h => h0R₂ (List.mem_toFinset.1 (h ▸ hm))
              rw [if_neg hne0, hRset_eq, std_unstd (by rw [hR₂_card]; omega)]; omega
          rw [hid₁, hid₂] at h1; exact h1
        have hU0_eq : Psi Rbar₁ = Psi Rbar₂ :=
          thetaN_injOn R₁.length hU0₁_c (hRlen_eq ▸ hU0₂_c) (hRlen_eq ▸ hU_eq)
        have hRbar_eq : Rbar₁ = Rbar₂ :=
          (ih R₁.length hR₁_lt).2.1 hRbar₁_in (hRlen_eq ▸ hRbar₂_in) hU0_eq
        have hR_eq : R₁ = R₂ := by
          have := congrArg (List.map (unstd R₁.toFinset)) hRbar_eq
          rw [map_unstd_std] at this
          rw [hRset_eq, map_unstd_std] at this
          exact this
        rw [hL_eq, hR_eq]
      -- Step 3: Surjectivity
      have hsurj : Set.SurjOn Psi (Av2314Set (n + 1)) {t | t.isCallan (n + 1)} := by
        intro T hT
        cases T with | node v cs =>
        have hv : v = 0 := hT.1; subst hv
        have hcs_ne : cs ≠ [] := by
          intro hnil; subst hnil
          have := hT.2.1.length_eq; simp [CTree.labels_node] at this
        have hsp := List.dropLast_append_getLast hcs_ne
        set segPref := cs.dropLast
        set V' := cs.getLast hcs_ne
        set U' := CTree.node 0 segPref
        have hT_eq : CTree.node 0 cs = CTree.node 0 (segPref ++ [V']) := by rw [hsp]
        rw [hT_eq] at hT ⊢
        have hT_nd := CTree.nodup_labels_of_isCallan hT
        rw [CTree.labels_node, List.nodup_cons, List.flatMap_append, List.flatMap_singleton, List.nodup_append] at hT_nd
        set sR : Finset ℕ := (segPref.flatMap CTree.labels).toFinset
        have hn_in_V' : n + 1 ∈ V'.labels := by
          have hlast := CTree.max_label_is_last_leaf hT
          have hlv : (CTree.node 0 (segPref ++ [V'])).leaves = (if segPref = [] then [] else U'.leaves) ++ V'.leaves :=
            CTree.leaves_join U' V'
          rw [hlv, List.getLast?_append_of_ne_nil _ V'.leaves_nonempty] at hlast
          have hm : n + 1 ∈ V'.leaves := List.mem_of_getLast? hlast
          exact V'.leaves_subset_labels (n + 1) hm
        set sL : Finset ℕ := V'.labels.toFinset.erase (n + 1)
        have h0_not_sR : 0 ∉ sR := fun h => hT_nd.1 (List.mem_append_left _ (List.mem_toFinset.1 h))
        have h0_not_V' : 0 ∉ V'.labels := fun h => hT_nd.1 (List.mem_append_right _ h)
        have h0_not_sL : 0 ∉ sL := fun h => h0_not_V' (List.mem_toFinset.1 (Finset.mem_of_mem_erase h))
        have hdisj_LR : Disjoint sL sR := by
          rw [Finset.disjoint_left]; intro x hxL hxR
          exact hT_nd.2.2.2 x (List.mem_toFinset.1 hxR) x (List.mem_toFinset.1 (Finset.mem_of_mem_erase hxL)) rfl
        have hn_not_sR : n + 1 ∉ sR := fun h =>
          hT_nd.2.2.2 (n + 1) (List.mem_toFinset.1 h) (n + 1) hn_in_V' rfl
        have hsR_lt : ∀ x ∈ sR, 0 < x ∧ x < n + 1 := by
          intro x hx
          have hxT : x ∈ (CTree.node 0 (segPref ++ [V'])).labels := by
            rw [CTree.labels_node, List.flatMap_append, List.flatMap_singleton]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_toFinset.1 hx))
          have hle : x ≤ n + 1 := by have := List.mem_range.1 (hT.2.1.mem_iff.1 hxT); omega
          exact ⟨Nat.pos_of_ne_zero (fun h => h0_not_sR (h ▸ hx)),
                 lt_of_le_of_ne hle (fun h => hn_not_sR (h ▸ hx))⟩
        have hsL_lt : ∀ x ∈ sL, 0 < x ∧ x < n + 1 := by
          intro x hx
          have hxT : x ∈ (CTree.node 0 (segPref ++ [V'])).labels := by
            rw [CTree.labels_node, List.flatMap_append, List.flatMap_singleton]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_toFinset.1 (Finset.mem_of_mem_erase hx)))
          have hle : x ≤ n + 1 := by have := List.mem_range.1 (hT.2.1.mem_iff.1 hxT); omega
          exact ⟨Nat.pos_of_ne_zero (fun h => h0_not_sL (h ▸ hx)),
                 lt_of_le_of_ne hle (Finset.ne_of_mem_erase hx)⟩
        have hmR_eq : sR.card = (segPref.flatMap CTree.labels).length := List.toFinset_card_of_nodup hT_nd.2.1
        have hmL_eq : sL.card + 1 = V'.labels.length := by
          rw [Finset.card_erase_of_mem (List.mem_toFinset.2 hn_in_V'), List.toFinset_card_of_nodup hT_nd.2.2.1]
          have : 1 ≤ V'.labels.length := List.length_pos_iff.2 (List.ne_nil_of_mem hn_in_V')
          omega
        have hsum_card : sL.card + sR.card = n := by
          have hlenT := hT.2.1.length_eq
          rw [CTree.labels_node, List.length_cons, List.flatMap_append, List.flatMap_singleton,
              List.length_append, List.length_range] at hlenT
          omega
        -- Standardize U' and V' to U and V
        set mR := sR.card
        set mL := sL.card
        set gU : ℕ → ℕ := fun x => if x = 0 then 0 else std sR x + 1
        set gV : ℕ → ℕ := fun x => if x = n + 1 then mL else std sL x
        set U := U'.mapLabels gU
        set V := V'.mapLabels gV
        have hgU_mono : ∀ x ∈ U'.labels, ∀ y ∈ U'.labels, x < y → gU x < gU y := by
          intro x hx y hy hxy
          rw [CTree.labels_node, List.mem_cons] at hx hy
          simp only [gU]
          rcases hx with rfl | hxR
          · rcases hy with rfl | hyR
            · omega
            · have hy0 : y ≠ 0 := fun h => h0_not_sR (h ▸ List.mem_toFinset.2 hyR)
              rw [if_pos rfl, if_neg hy0]; omega
          · have hx0 : x ≠ 0 := fun h => h0_not_sR (h ▸ List.mem_toFinset.2 hxR)
            rcases hy with rfl | hyR
            · omega
            · have hy0 : y ≠ 0 := fun h => h0_not_sR (h ▸ List.mem_toFinset.2 hyR)
              rw [if_neg hx0, if_neg hy0]
              have hlt_s : std sR x < std sR y := (std_lt_iff (List.mem_toFinset.2 hxR) (List.mem_toFinset.2 hyR)).2 hxy
              omega
        have hgV_mono : ∀ x ∈ V'.labels, ∀ y ∈ V'.labels, x < y → gV x < gV y := by
          intro x hx y hy hxy
          have hxle : x ≤ n + 1 := by
            have hxT : x ∈ (CTree.node 0 (segPref ++ [V'])).labels := by
              rw [CTree.labels_node, List.flatMap_append, List.flatMap_singleton]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
            have := List.mem_range.1 (hT.2.1.mem_iff.1 hxT); omega
          have hyle : y ≤ n + 1 := by
            have hyT : y ∈ (CTree.node 0 (segPref ++ [V'])).labels := by
              rw [CTree.labels_node, List.flatMap_append, List.flatMap_singleton]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hy)
            have := List.mem_range.1 (hT.2.1.mem_iff.1 hyT); omega
          simp only [gV]
          by_cases hxn : x = n + 1 <;> by_cases hyn : y = n + 1 <;> simp only [hxn, hyn, ↓reduceIte]
          · omega
          · omega
          · exact std_lt (Finset.mem_erase.2 ⟨hxn, List.mem_toFinset.2 hx⟩)
          · exact (std_lt_iff (Finset.mem_erase.2 ⟨hxn, List.mem_toFinset.2 hx⟩)
              (Finset.mem_erase.2 ⟨hyn, List.mem_toFinset.2 hy⟩)).2 hxy
        have hU'_inc : U'.isIncreasing := by
          rw [CTree.isIncreasing_node]
          intro c hc
          exact (CTree.isIncreasing_node 0 (segPref ++ [V'])).1 hT.2.2.1 c (List.mem_append_left _ hc)
        have hV'_inc : V'.isIncreasing :=
          ((CTree.isIncreasing_node 0 (segPref ++ [V'])).1 hT.2.2.1 V' (by simp)).2
        have hU_c : U.isCallan mR := by
          refine ⟨by rw [CTree.mapLabels_val]; rfl, ?_, CTree.mapLabels_isIncreasing_on hU'_inc hgU_mono, ?_⟩
          · rw [list_perm_range_iff, CTree.mapLabels_labels]
            have hU'_nd : U'.labels.Nodup := by
              rw [CTree.labels_node, List.nodup_cons]
              exact ⟨fun h => h0_not_sR (List.mem_toFinset.2 h), hT_nd.2.1⟩
            refine ⟨?_, by rw [List.length_map, CTree.labels_node, List.length_cons, ← hmR_eq], ?_⟩
            · rw [List.nodup_map_iff_inj_on hU'_nd]
              intro x hx y hy hxy
              rcases lt_trichotomy x y with h | h | h
              · exact absurd hxy (ne_of_lt (hgU_mono x hx y hy h))
              · exact h
              · exact absurd hxy (ne_of_gt (hgU_mono y hy x hx h))
            · intro z hz; rw [List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz
              rw [CTree.labels_node, List.mem_cons] at hx
              simp only [gU]
              rcases hx with rfl | hxR
              · simp
              · have hx0 : x ≠ 0 := fun h => h0_not_sR (h ▸ List.mem_toFinset.2 hxR)
                rw [if_neg hx0]; have h1 : std sR x < mR := std_lt (List.mem_toFinset.2 hxR); omega
          · have hU'_pw : U'.leaves.Pairwise (· < ·) := by
              have hpw := hT.2.2.2
              change (CTree.node 0 (U'.children ++ [V'])).leaves.Pairwise (· < ·) at hpw; rw [CTree.leaves_join U' V'] at hpw
              split_ifs at hpw with hnil
              · simp only [U', CTree.children] at hnil; simp [U', hnil, CTree.leaves_node_nil]
              · exact (List.pairwise_append.1 hpw).1
            exact CTree.mapLabels_pairwise_leaves hU'_pw (fun x hx y hy =>
              hgU_mono x (U'.leaves_subset_labels x hx) y (U'.leaves_subset_labels y hy))
        have hV_c : V.isCallan mL := by
          have hV_root : V.val = 0 := by
            rw [CTree.mapLabels_val]
            by_cases hmL0 : mL = 0
            · have hcard1 : V'.labels.length = 1 := by omega
              have hv_eq : V'.val = n + 1 := by
                cases hV'eq : V' with | node vv csv =>
                rw [hV'eq] at hn_in_V' hcard1
                cases csv with
                | nil =>
                  rw [CTree.labels_node, List.flatMap_nil] at hn_in_V'
                  exact (List.mem_singleton.1 hn_in_V').symm
                | cons c rest =>
                  have hpos : 0 < c.labels.length := List.length_pos_iff.2 (List.ne_nil_of_mem c.val_mem_labels)
                  simp only [CTree.labels_node, List.length_cons, List.flatMap_cons, List.length_append] at hcard1
                  omega
              simp [gV, hv_eq, hmL0]
            · have hne_sL : sL.Nonempty := Finset.card_pos.1 (by omega)
              have hv_ne_n : V'.val ≠ n + 1 := by
                intro hvn
                have hsub : ∀ x ∈ V'.labels, x = n + 1 := by
                  intro x hx
                  have hxT : x ∈ (CTree.node 0 (segPref ++ [V'])).labels := by
                    rw [CTree.labels_node, List.flatMap_append, List.flatMap_singleton]
                    exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
                  have hle : x ≤ n + 1 := by have := List.mem_range.1 (hT.2.1.mem_iff.1 hxT); omega
                  rcases CTree.isIncreasing_val_lt V' hV'_inc x hx with h | h <;> omega
                obtain ⟨y, hy⟩ := hne_sL
                exact Finset.ne_of_mem_erase hy (hsub y (List.mem_toFinset.1 (Finset.mem_of_mem_erase hy)))
              have hv_in : V'.val ∈ sL := Finset.mem_erase.2 ⟨hv_ne_n, List.mem_toFinset.2 V'.val_mem_labels⟩
              simp only [gV, if_neg hv_ne_n]
              by_contra hpos
              have hlt0 : 0 < std sL V'.val := Nat.pos_of_ne_zero hpos
              have hu0 := unstd_mem (s := sL) (k := 0) (by have := std_lt hv_in; omega)
              have hlt_v : unstd sL 0 < V'.val := by
                rw [← unstd_std hv_in]
                exact (unstd_lt_iff (by have := std_lt hv_in; omega) (std_lt hv_in)).2 hlt0
              have hu0_lab : unstd sL 0 ∈ V'.labels := List.mem_toFinset.1 (Finset.mem_of_mem_erase hu0)
              rcases CTree.isIncreasing_val_lt V' hV'_inc (unstd sL 0) hu0_lab with h | h <;> omega
          refine ⟨hV_root, ?_, CTree.mapLabels_isIncreasing_on hV'_inc hgV_mono, ?_⟩
          · rw [list_perm_range_iff, CTree.mapLabels_labels]
            refine ⟨?_, by rw [List.length_map, ← hmL_eq], ?_⟩
            · rw [List.nodup_map_iff_inj_on hT_nd.2.2.1]
              intro x hx y hy hxy
              rcases lt_trichotomy x y with h | h | h
              · exact absurd hxy (ne_of_lt (hgV_mono x hx y hy h))
              · exact h
              · exact absurd hxy (ne_of_gt (hgV_mono y hy x hx h))
            · intro z hz; rw [List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz
              simp only [gV]; split_ifs with hxn
              · omega
              · have h1 : std sL x < mL := std_lt (Finset.mem_erase.2 ⟨hxn, List.mem_toFinset.2 hx⟩); omega
          · have hV'_pw : V'.leaves.Pairwise (· < ·) := by
              have hpw := hT.2.2.2
              change (CTree.node 0 (U'.children ++ [V'])).leaves.Pairwise (· < ·) at hpw; rw [CTree.leaves_join U' V'] at hpw
              split_ifs at hpw with hnil
              · simpa using hpw
              · exact (List.pairwise_append.1 hpw).2.1
            exact CTree.mapLabels_pairwise_leaves hV'_pw (fun x hx y hy =>
              hgV_mono x (V'.leaves_subset_labels x hx) y (V'.leaves_subset_labels y hy))
        -- Invert thetaN on U, and invert Psi on U0 and V
        obtain ⟨U₀, hU0_c, hthU0⟩ := (thetaN_bijOn mR).2.2 hU_c
        obtain ⟨Rbar, hRbar_in, hPsiR⟩ := (ih mR (by omega)).2.2 hU0_c
        obtain ⟨Lbar, hLbar_in, hPsiL⟩ := (ih mL (by omega)).2.2 hV_c
        set L := Lbar.map (unstd sL)
        set R := Rbar.map (unstd sR)
        obtain ⟨hL_nd, hL_fin⟩ := map_unstd_nodup hLbar_in.1
        obtain ⟨hR_nd, hR_fin⟩ := map_unstd_nodup hRbar_in.1
        have h0_not_L : 0 ∉ L := fun h => h0_not_sL (hL_fin ▸ List.mem_toFinset.2 h)
        have hP_perm : (L ++ [0] ++ R).Perm (List.range (n + 1)) := by
          rw [list_perm_range_iff]
          refine ⟨?_, ?_, ?_⟩
          · rw [List.append_assoc, List.singleton_append, List.nodup_append, List.nodup_cons]
            refine ⟨hL_nd, ⟨fun h => h0_not_sR (hR_fin ▸ List.mem_toFinset.2 h), hR_nd⟩, fun a ha b hb hab => ?_⟩
            subst hab
            rcases List.mem_cons.1 hb with rfl | hbR
            · exact h0_not_L ha
            · exact Finset.disjoint_left.1 hdisj_LR (hL_fin ▸ List.mem_toFinset.2 ha) (hR_fin ▸ List.mem_toFinset.2 hbR)
          · simp [L, R, hLbar_in.1.length_eq, hRbar_in.1.length_eq]; omega
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with (hxL | rfl) | hxR
            · exact (hsL_lt x (hL_fin ▸ List.mem_toFinset.2 hxL)).2
            · omega
            · exact (hsR_lt x (hR_fin ▸ List.mem_toFinset.2 hxR)).2
        -- Show Av2314List (L ++ [0] ++ R)
        have hP_av : Av2314List (L ++ [0] ++ R) := by
          rw [av2314_split_zero hP_perm]
          refine ⟨?_, ?_, ?_⟩
          · exact (av2314_map_order (fun x hx y hy =>
              unstd_lt_iff (List.mem_range.1 (hLbar_in.1.mem_iff.1 hx))
                           (List.mem_range.1 (hLbar_in.1.mem_iff.1 hy)))).2 hLbar_in.2
          · exact (av2314_map_order (fun x hx y hy =>
              unstd_lt_iff (List.mem_range.1 (hRbar_in.1.mem_iff.1 hx))
                           (List.mem_range.1 (hRbar_in.1.mem_iff.1 hy)))).2 hRbar_in.2
          · intro r hr
            have hr_sR : r ∈ sR := hR_fin ▸ List.mem_toFinset.2 hr
            -- r is a label of U', so r <= max(sR) = rightmost leaf of U' < leftmost leaf of V' = fPermAux L (n + 1)
            have hinit_ne : segPref ≠ [] := by
              intro hnil; simp only [sR, hnil, List.flatMap_nil, List.toFinset_nil, Finset.notMem_empty] at hr_sR
            have hU_last : U.leaves.getLast? = some mR := CTree.max_label_is_last_leaf hU_c
            have hmR_pos : 1 ≤ mR := Finset.card_pos.2 ⟨r, hr_sR⟩
            -- Relate U'.leaves.getLast? to unstd sR (mR - 1)
            have hU'_eq_back : U.mapLabels (fun x => if x = 0 then 0 else unstd sR (x - 1)) = U' := by
              rw [CTree.mapLabels_comp]
              apply CTree.mapLabels_id_on
              intro x hx
              rw [CTree.labels_node, List.mem_cons] at hx
              simp only [Function.comp_def, gU]
              rcases hx with rfl | hxR
              · simp
              · have hx0 : x ≠ 0 := fun h => h0_not_sR (h ▸ List.mem_toFinset.2 hxR)
                rw [if_neg hx0, if_neg (by omega), Nat.add_sub_cancel, unstd_std (List.mem_toFinset.2 hxR)]
            have hV'_eq_back : V.mapLabels (fun x => if x < mL then unstd sL x else n + 1) = V' := by
              rw [CTree.mapLabels_comp]
              apply CTree.mapLabels_id_on
              intro x hx
              simp only [Function.comp_def, gV]
              by_cases hxn : x = n + 1
              · simp [hxn]
              · have hxs : x ∈ sL := Finset.mem_erase.2 ⟨hxn, List.mem_toFinset.2 hx⟩
                rw [if_neg hxn, if_pos (std_lt hxs), unstd_std hxs]
            have hmax_mem : unstd sR (mR - 1) ∈ U'.leaves := by
              rw [← hU'_eq_back, CTree.mapLabels_leaves, List.mem_map]
              refine ⟨mR, List.mem_of_getLast? hU_last, ?_⟩
              simp [show mR ≠ 0 by omega]
            have hfV'_mem : V'.f ∈ V'.leaves := by
              cases hlv : V'.leaves with
              | nil => exact absurd hlv V'.leaves_nonempty
              | cons hd tl => simp [CTree.f, hlv]
            have hpw := hT.2.2.2
            change (CTree.node 0 (U'.children ++ [V'])).leaves.Pairwise (· < ·) at hpw; rw [CTree.leaves_join U' V', if_neg (by simpa [U', CTree.children] using hinit_ne), List.pairwise_append] at hpw
            have hlt_max : unstd sR (mR - 1) < V'.f := hpw.2.2 _ hmax_mem _ hfV'_mem
            have hr_le : r ≤ unstd sR (mR - 1) := unstd_max hr_sR
            -- Finally show V'.f = fPermAux L (n + 1)
            have hV'_f_eq : V'.f = fPermAux L (n + 1) := by
              have h1 : V'.f = if V.f < mL then unstd sL V.f else n + 1 := by
                rw [← hV'_eq_back]
                cases hlv : V.leaves with
                | nil => exact absurd hlv V.leaves_nonempty
                | cons hd tl => simp [CTree.f, CTree.mapLabels_leaves, hlv]
              rw [h1]
              cases hL_eq : Lbar with
              | nil =>
                have hmL0 : mL = 0 := by have := hLbar_in.1.length_eq; simp [hL_eq] at this; omega
                simp [L, hL_eq, fPermAux, hmL0]
              | cons a tl =>
                have hmL_pos : 1 ≤ mL := by have := hLbar_in.1.length_eq; simp [hL_eq] at this; omega
                have hVf : V.f = fPerm Lbar := by
                  rw [← hPsiL]; exact ((ih mL (by omega)).1 Lbar hLbar_in).2 hmL_pos |>.1
                rw [hVf, fPerm, hLbar_in.1.length_eq, List.length_range]
                set fL' : ℕ → ℕ := fun x => if x < mL then unstd sL x else n + 1
                have hmapL : Lbar.map fL' = L := by
                  apply List.map_congr_left; intro k hk
                  have hkl := List.mem_range.1 (hLbar_in.1.mem_iff.1 hk)
                  simp [fL', hkl]
                have hfd : fL' mL = n + 1 := by simp only [fL', lt_irrefl, ↓reduceIte]
                have hord := fPermAux_map_order (l := Lbar) (f := fL') (d := mL)
                  (fun x hx => List.mem_range.1 (hLbar_in.1.mem_iff.1 hx))
                  (fun x hx y hy => by
                    have hxl := List.mem_range.1 (hLbar_in.1.mem_iff.1 hx)
                    have hyl := List.mem_range.1 (hLbar_in.1.mem_iff.1 hy)
                    simp only [fL', if_pos hxl, if_pos hyl]
                    exact unstd_lt_iff hxl hyl)
                  (fun x hx => by
                    have hxl := List.mem_range.1 (hLbar_in.1.mem_iff.1 hx)
                    simp only [fL', if_pos hxl, lt_irrefl, ↓reduceIte]
                    exact (hsL_lt _ (unstd_mem hxl)).2)
                rw [hmapL, hfd] at hord
                simpa [fL'] using hord.symm
            omega
        -- Finally show Psi (L ++ [0] ++ R) = node 0 (segPref ++ [V'])
        refine ⟨L ++ [0] ++ R, ⟨hP_perm, hP_av⟩, ?_⟩
        rw [Psi_split_zero h0_not_L]; dsimp only
        have hL_len : L.length = mL := by simp [L, hLbar_in.1.length_eq]
        have hR_len : R.length = mR := by simp [R, hRbar_in.1.length_eq]
        have hP_len : (L ++ [0] ++ R).length = n + 1 := hP_perm.length_eq.trans List.length_range
        have hL_std : L.map (std L.toFinset) = Lbar := by rw [hL_fin]; exact map_std_unstd hLbar_in.1
        have hR_std : R.map (std R.toFinset) = Rbar := by rw [hR_fin]; exact map_std_unstd hRbar_in.1
        rw [hL_std, hR_std, hL_len, hR_len, hP_len, hL_fin, hR_fin, hPsiL, hPsiR, hthU0]
        have hU'_back : U.mapLabels (fun x => if x = 0 then 0 else unstd sR (x - 1)) = U' := by
          rw [CTree.mapLabels_comp]
          apply CTree.mapLabels_id_on
          intro x hx
          rw [CTree.labels_node, List.mem_cons] at hx
          simp only [Function.comp_def, gU]
          rcases hx with rfl | hxR
          · simp
          · have hx0 : x ≠ 0 := fun h => h0_not_sR (h ▸ List.mem_toFinset.2 hxR)
            rw [if_neg hx0, if_neg (by omega), Nat.add_sub_cancel, unstd_std (List.mem_toFinset.2 hxR)]
        have hV'_back : V.mapLabels (fun x => if x < mL then unstd sL x else n + 1) = V' := by
          rw [CTree.mapLabels_comp]
          apply CTree.mapLabels_id_on
          intro x hx
          simp only [Function.comp_def, gV]
          by_cases hxn : x = n + 1
          · simp [hxn]
          · have hxs : x ∈ sL := Finset.mem_erase.2 ⟨hxn, List.mem_toFinset.2 hx⟩
            rw [if_neg hxn, if_pos (std_lt hxs), unstd_std hxs]
        rw [hU'_back, hV'_back]; rfl
      exact ⟨hprops, hinj, hsurj⟩

lemma Av2314_ncard (n : ℕ) :
    (Av2314Set n).ncard = ({t : CTree | t.isCallan n}).ncard := by
  obtain ⟨hprops, hinj, hsurj⟩ := Psi_main n
  have him : Psi '' Av2314Set n = {t : CTree | t.isCallan n} := by
    ext t; simp only [Set.mem_image]
    constructor
    · rintro ⟨l, hl, rfl⟩; exact (hprops l hl).1
    · intro ht; exact hsurj ht
  have hfin : (Av2314Set n).Finite := by
    have hsub : Av2314Set n ⊆ (List.range n).permutations.toFinset := by
      intro l hl
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
      exact hl.1
    exact ((List.range n).permutations.toFinset.finite_toSet).subset hsub
  rw [← him, ncard_image_of_injOn' hfin hinj]

-- Bridge pCatB = pCatC and Av1324B = Av1324List
lemma pCatB_eq_pCatC (n k : ℕ) : pCatB n k = pCatC n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [pCatB, pCatC, ih k]
      congr 2
      apply Finset.sum_congr rfl
      intro j _; exact ih j

lemma av1324B_iff_av1324List (l : List ℕ) : Av1324B l ↔ Av1324List l := Iff.rfl

-- Bridge Equiv.Perm (Fin n) <-> Av2314Set n and Av1234Set n
lemma permToList_av2314_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ¬ ContainsVincularTwoThreeOneFour π ↔ Av2314List (permToList π) := by
  constructor
  · intro h i₁ i₃ i₄ h1 h3 h4 h13 h34 ⟨h31, h12, h24⟩
    rw [permToList_length] at h1 h3 h4
    simp only [permToList_get] at h31 h12 h24
    exact h ⟨⟨i₁, by omega⟩, ⟨i₁ + 1, h1⟩, ⟨i₃, h3⟩, ⟨i₄, h4⟩, rfl,
      Fin.mk_lt_mk.2 h13, Fin.mk_lt_mk.2 h34, h31, h12, h24⟩
  · intro h ⟨i₁, i₂, i₃, i₄, h12_idx, h23, h34, h31, h12, h24⟩
    have h1 : i₁.val + 1 < (permToList π).length := by rw [permToList_length]; omega
    have h3 : i₃.val < (permToList π).length := by rw [permToList_length]; exact i₃.isLt
    have h4 : i₄.val < (permToList π).length := by rw [permToList_length]; exact i₄.isLt
    apply h i₁.val i₃.val i₄.val h1 h3 h4 (by have := Fin.lt_def.1 h23; omega) (by have := Fin.lt_def.1 h34; omega)
    simp only [permToList_get]
    have hi2 : (⟨i₁.val + 1, by rw [permToList_length] at h1; exact h1⟩ : Fin n) = i₂ := Fin.ext h12_idx.symm
    rw [hi2]
    exact ⟨h31, h12, h24⟩

lemma permToList_av1234_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ¬ ContainsVincularOneTwoThreeFour π ↔ Av1234List (permToList π) := by
  constructor
  · intro h i₁ i₂ i₄ h1 h2 h4 h12 h24 ⟨h12v, h23v, h34v⟩
    rw [permToList_length] at h1 h2 h4
    simp only [permToList_get] at h12v h23v h34v
    exact h ⟨⟨i₁, h1⟩, ⟨i₂, by omega⟩, ⟨i₂ + 1, h2⟩, ⟨i₄, h4⟩,
      Fin.mk_lt_mk.2 h12, rfl, Fin.mk_lt_mk.2 h24, h12v, h23v, h34v⟩
  · intro h ⟨i₁, i₂, i₃, i₄, h12, h23_idx, h34, h12v, h23v, h34v⟩
    have h1 : i₁.val < (permToList π).length := by rw [permToList_length]; exact i₁.isLt
    have h2 : i₂.val + 1 < (permToList π).length := by rw [permToList_length]; omega
    have h4 : i₄.val < (permToList π).length := by rw [permToList_length]; exact i₄.isLt
    apply h i₁.val i₂.val i₄.val h1 h2 h4 (by have := Fin.lt_def.1 h12; omega) (by have := Fin.lt_def.1 h34; omega)
    simp only [permToList_get]
    have hi3 : (⟨i₂.val + 1, by rw [permToList_length] at h2; exact h2⟩ : Fin n) = i₃ := Fin.ext h23_idx.symm
    rw [hi3]
    exact ⟨h12v, h23v, h34v⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  have h1 : Nat.card {π : Equiv.Perm (Fin n) // ¬ ContainsVincularTwoThreeOneFour π} =
      (Av2314Set n).ncard := by
    rw [← Nat.card_coe_set_eq]
    apply Nat.card_congr
    exact Equiv.ofBijective
      (fun ⟨π, hπ⟩ => ⟨permToList π, permToList_perm π, (permToList_av2314_iff π).1 hπ⟩)
      ⟨fun ⟨π₁, _⟩ ⟨π₂, _⟩ h => Subtype.ext (permToList_injective (congrArg Subtype.val h)),
       fun ⟨l, hp, hav⟩ => by
         obtain ⟨π, rfl⟩ := permToList_surjective l hp
         exact ⟨⟨π, (permToList_av2314_iff π).2 hav⟩, rfl⟩⟩
  have h2 : Nat.card {π : Equiv.Perm (Fin n) // ¬ ContainsVincularOneTwoThreeFour π} =
      ({l : List ℕ | l.Perm (List.range n) ∧ Av1324B l}).ncard := by
    rw [← Nat.card_coe_set_eq]
    apply Nat.card_congr
    have e1 : {π : Equiv.Perm (Fin n) // ¬ ContainsVincularOneTwoThreeFour π} ≃
        {l : List ℕ // l.Perm (List.range n) ∧ Av1234List l} :=
      Equiv.ofBijective
        (fun ⟨π, hπ⟩ => ⟨permToList π, permToList_perm π, (permToList_av1234_iff π).1 hπ⟩)
        ⟨fun ⟨π₁, _⟩ ⟨π₂, _⟩ h => Subtype.ext (permToList_injective (congrArg Subtype.val h)),
         fun ⟨l, hp, hav⟩ => by
           obtain ⟨π, rfl⟩ := permToList_surjective l hp
           exact ⟨⟨π, (permToList_av1234_iff π).2 hav⟩, rfl⟩⟩
    exact e1.trans (equivAv1234_Av1324 n)
  rw [h1, h2, Av2314_ncard n, (CallanTree_ncard n).2, (Av1324B_ncard n).2]
  apply Finset.sum_congr rfl
  intro k _
  exact (pCatB_eq_pCatC n k).symm
