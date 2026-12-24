import Mathlib

/-!
# OEIS A386884, part 1: counting the two-slab families

The OEIS entry speaks of *cuboids*.  In these files a cuboid placed at a particular position
in the cube is called a *box*, and a *shape* is the unordered triple of its side lengths, stored
as a sorted triple.  The sequence counts sets of four different strict cuboids, where two
cuboids are the same when they have the same shape.
`sh n u v` is the shape of a `u × v × n` box when `u, v ≤ n`.

`fam n a p q` is the family of four shapes obtained by cutting the `n × n × n` cube into slabs
of thickness `a` and `n - a`, then cutting the first slab at `p` and the second at `q`:

    (a, p, n), (a, n-p, n), (n-a, q, n), (n-a, n-q, n).

`Pat n` is the set of such families in which every box is strict (three different sides) and
the four shapes are different.  The main result of this file is

    (Pat n).ncard = (n - 4) * tri ((n - 4 + 1) / 2).
-/

namespace A386884

/-- Triangular number `T(k) = 1 + 2 + ⋯ + k`. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

/-- The shape (sorted triple) of a `u × v × n` box, when `u, v ≤ n`. -/
def sh (n u v : ℕ) : ℕ × ℕ × ℕ := (min u v, max u v, n)

theorem sh_eq_iff {n u v u' v' : ℕ} :
    sh n u v = sh n u' v' ↔ (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  simp only [sh, Prod.mk.injEq, and_true]
  constructor <;> intro h <;> omega

theorem sh_comm (n u v : ℕ) : sh n u v = sh n v u := by
  rw [sh_eq_iff]; omega

/-- The four shapes produced by cuts at `a`, then `p` and `q`. -/
def fam (n a p q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {sh n a p, sh n a (n - p), sh n (n - a) q, sh n (n - a) (n - q)}

/-- The cuts `a, p, q` give four strict boxes of four different shapes. -/
def Valid (n a p q : ℕ) : Prop :=
  0 < a ∧ a < n ∧ 0 < p ∧ p < n ∧ 0 < q ∧ q < n ∧
  p ≠ a ∧ p + a ≠ n ∧ q + a ≠ n ∧ q ≠ a ∧ 2 * p ≠ n ∧ 2 * q ≠ n ∧
  (2 * a = n → p ≠ q ∧ p + q ≠ n)

/-- The set of two-slab families of four different strict cuboids (as shapes). -/
def Pat (n : ℕ) : Set (Finset (ℕ × ℕ × ℕ)) :=
  {T | ∃ a p q, Valid n a p q ∧ T = fam n a p q}

/-! ## Symmetries of `fam` -/

theorem fam_flip_p {n a p q : ℕ} (hp : p ≤ n) : fam n a (n - p) q = fam n a p q := by
  simp only [fam, Nat.sub_sub_self hp]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem fam_flip_q {n a p q : ℕ} (hq : q ≤ n) : fam n a p (n - q) = fam n a p q := by
  simp only [fam, Nat.sub_sub_self hq]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem fam_flip_a {n a p q : ℕ} (ha : a ≤ n) : fam n (n - a) q p = fam n a p q := by
  simp only [fam, Nat.sub_sub_self ha]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem fam_grid (n a p : ℕ) : fam n a p p = fam n p a a := by
  simp only [fam, sh_comm n a p, sh_comm n a (n - p), sh_comm n (n - a) p,
    sh_comm n (n - a) (n - p)]
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-! ## Canonical cuts -/

/-- Canonical representatives: one triple `(a, p, q)` per family. -/
def Canon (n a p q : ℕ) : Prop :=
  0 < a ∧ 0 < p ∧ 0 < q ∧ 2 * p < n ∧ 2 * q < n ∧ p ≠ a ∧ q ≠ a ∧
  ((2 * a < n ∧ (p ≠ q ∨ a < p)) ∨ (2 * a = n ∧ p < q))

theorem Canon.valid {n a p q : ℕ} (h : Canon n a p q) : Valid n a p q := by
  unfold Canon at h; unfold Valid; omega

theorem mem_fam {n a p q : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ fam n a p q ↔
      x = sh n a p ∨ x = sh n a (n - p) ∨ x = sh n (n - a) q ∨ x = sh n (n - a) (n - q) := by
  simp [fam]

/-- Two canonical triples with the same family are equal. -/
theorem canon_inj {n a p q a' p' q' : ℕ} (h : Canon n a p q) (h' : Canon n a' p' q')
    (e : fam n a p q = fam n a' p' q') : a = a' ∧ p = p' ∧ q = q' := by
  have m1 : sh n a p ∈ fam n a' p' q' := e ▸ mem_fam.2 (Or.inl rfl)
  have m2 : sh n (n - a) (n - q) ∈ fam n a' p' q' := e ▸ mem_fam.2 (by simp)
  have m3 : sh n a' p' ∈ fam n a p q := e ▸ mem_fam.2 (Or.inl rfl)
  have m4 : sh n (n - a') (n - q') ∈ fam n a p q := e ▸ mem_fam.2 (by simp)
  have m5 : sh n (n - a) q ∈ fam n a' p' q' := e ▸ mem_fam.2 (by simp)
  simp only [mem_fam, sh_eq_iff] at m1 m2 m3 m4 m5
  clear e
  obtain ⟨ha, hp, hq, hp2, hq2, hpa, hqa, hc⟩ := h
  obtain ⟨ha', hp', hq', hp2', hq2', hpa', hqa', hc'⟩ := h'
  have e1 : n - a + a = n := by omega
  have e2 : n - p + p = n := by omega
  have e3 : n - q + q = n := by omega
  have e4 : n - a' + a' = n := by omega
  have e5 : n - p' + p' = n := by omega
  have e6 : n - q' + q' = n := by omega
  generalize n - a = na at *
  generalize n - p = np at *
  generalize n - q = nq at *
  generalize n - a' = na' at *
  generalize n - p' = np' at *
  generalize n - q' = nq' at *
  rcases hc with hc | hc <;> rcases hc' with hc' | hc'
  · clear m3 m4 m5; omega
  · clear m1 m3 m4 m5; omega
  · clear m1 m2 m3 m5; omega
  · clear m2 m4
    obtain rfl : a = a' := by omega
    obtain rfl : na = a := by omega
    obtain rfl : na' = na := by omega
    obtain rfl : p = p' := by clear m5; omega
    omega

/-- Every valid triple has a canonical triple with the same family. -/
theorem exists_canon {n a p q : ℕ} (h : Valid n a p q) :
    ∃ a' p' q', Canon n a' p' q' ∧ fam n a' p' q' = fam n a p q := by
  unfold Valid at h
  -- first make `2 * p < n` and `2 * q < n`
  wlog hp : 2 * p < n generalizing p
  · obtain ⟨a', p', q', hc, he⟩ := this (p := n - p) (by omega) (by omega)
    exact ⟨a', p', q', hc, he.trans (fam_flip_p (by omega))⟩
  wlog hq : 2 * q < n generalizing q
  · obtain ⟨a', p', q', hc, he⟩ := this (q := n - q) (by omega) (by omega)
    exact ⟨a', p', q', hc, he.trans (fam_flip_q (by omega))⟩
  -- then `2 * a ≤ n`
  wlog ha : 2 * a ≤ n generalizing a p q
  · obtain ⟨a', p', q', hc, he⟩ := this (a := n - a) (p := q) (q := p) (by omega) (by omega) (by omega) (by omega)
    exact ⟨a', p', q', hc, he.trans (fam_flip_a (by omega))⟩
  by_cases h2 : 2 * a = n
  · by_cases hpq : p < q
    · exact ⟨a, p, q, by unfold Canon; omega, rfl⟩
    · refine ⟨a, q, p, by unfold Canon; omega, ?_⟩
      have : n - a = a := by omega
      have := fam_flip_a (n := n) (a := a) (p := p) (q := q) (by omega)
      rwa [‹n - a = a›] at this
  · by_cases hg : p = q ∧ p < a
    · obtain ⟨rfl, hpa⟩ := hg
      exact ⟨p, a, a, by unfold Canon; omega, (fam_grid n a p).symm⟩
    · exact ⟨a, p, q, by unfold Canon; omega, rfl⟩

theorem mem_Pat_iff {n : ℕ} {T : Finset (ℕ × ℕ × ℕ)} :
    T ∈ Pat n ↔ ∃ a p q, Canon n a p q ∧ T = fam n a p q := by
  constructor
  · rintro ⟨a, p, q, hv, rfl⟩
    obtain ⟨a', p', q', hc, he⟩ := exists_canon hv
    exact ⟨a', p', q', hc, he.symm⟩
  · rintro ⟨a, p, q, hc, rfl⟩
    exact ⟨a, p, q, hc.valid, rfl⟩

/-! ## Counting canonical triples -/

/-- Triples `(a, p, q)` of pairwise different numbers in `1..h`, stored as `⟨(a, p), q⟩`. -/
def D3 (h : ℕ) : Finset (Σ _ : ℕ × ℕ, ℕ) :=
  (Finset.Icc 1 h).offDiag.sigma fun ap => ((Finset.Icc 1 h).erase ap.1).erase ap.2

/-- Pairs `i < j < h`, stored as `⟨j, i⟩`. They stand for `i + 1 < j + 1` in `1..h`. -/
def D2 (h : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range h).sigma fun j => Finset.range j

theorem card_D3 (h : ℕ) : (D3 h).card = (h * h - h) * (h - 2) := by
  unfold D3
  rw [Finset.card_sigma]
  have : ∀ ap ∈ (Finset.Icc 1 h).offDiag,
      (((Finset.Icc 1 h).erase ap.1).erase ap.2).card = h - 2 := by
    intro ap hap
    rw [Finset.mem_offDiag] at hap
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem hap.1, Nat.card_Icc]
    · omega
    · exact Finset.mem_erase.2 ⟨hap.2.2.symm, hap.2.1⟩
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.offDiag_card, Nat.card_Icc]
  simp

theorem card_D2 (h : ℕ) : (D2 h).card * 2 = h * (h - 1) := by
  unfold D2
  rw [Finset.card_sigma]
  simp only [Finset.card_range]
  exact Finset.sum_range_id_mul_two h

/-- The finite set of all two-slab families, listed without repetition. -/
def SF (n : ℕ) : Finset (Finset (ℕ × ℕ × ℕ)) :=
  ((D3 ((n - 1) / 2)).image fun t => fam n t.1.1 t.1.2 t.2) ∪
  ((D2 ((n - 1) / 2)).image fun t => fam n (t.2 + 1) (t.1 + 1) (t.1 + 1)) ∪
  (if n % 2 = 0 then (D2 ((n - 1) / 2)).image fun t => fam n (n / 2) (t.2 + 1) (t.1 + 1) else ∅)

theorem mem_D3 {h : ℕ} {t : Σ _ : ℕ × ℕ, ℕ} :
    t ∈ D3 h ↔ 1 ≤ t.1.1 ∧ t.1.1 ≤ h ∧ 1 ≤ t.1.2 ∧ t.1.2 ≤ h ∧ 1 ≤ t.2 ∧ t.2 ≤ h ∧
      t.1.1 ≠ t.1.2 ∧ t.2 ≠ t.1.1 ∧ t.2 ≠ t.1.2 := by
  simp only [D3, Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_erase, Finset.mem_Icc]
  tauto

theorem mem_D2 {h : ℕ} {t : Σ _ : ℕ, ℕ} : t ∈ D2 h ↔ t.1 < h ∧ t.2 < t.1 := by
  simp [D2]

theorem Pat_eq (n : ℕ) : Pat n = ↑(SF n) := by
  ext T
  rw [mem_Pat_iff]
  simp only [SF, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
    Finset.mem_coe]
  constructor
  · rintro ⟨a, p, q, hc, rfl⟩
    unfold Canon at hc
    by_cases h2 : 2 * a = n
    · right
      simp only [show n % 2 = 0 by omega, ↓reduceIte]
      refine Finset.mem_image.2 ⟨⟨q - 1, p - 1⟩, mem_D2.2 (by dsimp only; omega), ?_⟩
      dsimp only
      congr 1 <;> omega
    · left
      by_cases hpq : p = q
      · right
        subst hpq
        refine ⟨⟨p - 1, a - 1⟩, mem_D2.2 (by dsimp only; omega), ?_⟩
        dsimp only
        congr 1 <;> omega
      · left
        exact ⟨⟨(a, p), q⟩, mem_D3.2 (by dsimp only; omega), rfl⟩
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hT)
    · rw [mem_D3] at ht
      exact ⟨_, _, _, by unfold Canon; omega, rfl⟩
    · rw [mem_D2] at ht
      exact ⟨_, _, _, by unfold Canon; omega, rfl⟩
    · split_ifs at hT with he
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hT
        rw [mem_D2] at ht
        exact ⟨_, _, _, by unfold Canon; omega, rfl⟩
      · simp at hT

theorem card_SF (n : ℕ) :
    (SF n).card = (D3 ((n - 1) / 2)).card + (D2 ((n - 1) / 2)).card +
      (if n % 2 = 0 then (D2 ((n - 1) / 2)).card else 0) := by
  unfold SF
  have i1 : Set.InjOn (fun t : Σ _ : ℕ × ℕ, ℕ => fam n t.1.1 t.1.2 t.2)
      (D3 ((n - 1) / 2)) := by
    rintro ⟨⟨a, p⟩, q⟩ ht ⟨⟨a', p'⟩, q'⟩ ht' e
    rw [Finset.mem_coe, mem_D3] at ht ht'
    dsimp only at ht ht' e
    obtain ⟨rfl, rfl, rfl⟩ := canon_inj (by unfold Canon; omega) (by unfold Canon; omega) e
    rfl
  have i2 : Set.InjOn (fun t : Σ _ : ℕ, ℕ => fam n (t.2 + 1) (t.1 + 1) (t.1 + 1))
      (D2 ((n - 1) / 2)) := by
    rintro ⟨j, i⟩ ht ⟨j', i'⟩ ht' e
    rw [Finset.mem_coe, mem_D2] at ht ht'
    dsimp only at ht ht' e
    have := canon_inj (by unfold Canon; omega) (by unfold Canon; omega) e
    obtain ⟨rfl, rfl⟩ : j = j' ∧ i = i' := by omega
    rfl
  have i3 : n % 2 = 0 → Set.InjOn (fun t : Σ _ : ℕ, ℕ => fam n (n / 2) (t.2 + 1) (t.1 + 1))
      (D2 ((n - 1) / 2)) := by
    rintro he ⟨j, i⟩ ht ⟨j', i'⟩ ht' e
    rw [Finset.mem_coe, mem_D2] at ht ht'
    dsimp only at ht ht' e
    have := canon_inj (by unfold Canon; omega) (by unfold Canon; omega) e
    obtain ⟨rfl, rfl⟩ : j = j' ∧ i = i' := by omega
    rfl
  have d12 : Disjoint ((D3 ((n - 1) / 2)).image fun t => fam n t.1.1 t.1.2 t.2)
      ((D2 ((n - 1) / 2)).image fun t => fam n (t.2 + 1) (t.1 + 1) (t.1 + 1)) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨t', ht', e⟩ := Finset.mem_image.1 h2
    rw [mem_D3] at ht
    rw [mem_D2] at ht'
    have := canon_inj (by unfold Canon; omega) (by unfold Canon; omega) e
    omega
  have d3 : Disjoint (((D3 ((n - 1) / 2)).image fun t => fam n t.1.1 t.1.2 t.2) ∪
      ((D2 ((n - 1) / 2)).image fun t => fam n (t.2 + 1) (t.1 + 1) (t.1 + 1)))
      (if n % 2 = 0 then (D2 ((n - 1) / 2)).image fun t => fam n (n / 2) (t.2 + 1) (t.1 + 1)
        else ∅) := by
    split_ifs with he
    · rw [Finset.disjoint_left]
      intro T h1 h2
      obtain ⟨t', ht', e⟩ := Finset.mem_image.1 h2
      rw [mem_D2] at ht'
      rcases Finset.mem_union.1 h1 with h1 | h1
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
        rw [mem_D3] at ht
        have := canon_inj (by unfold Canon; omega) (by unfold Canon; omega) e
        omega
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
        rw [mem_D2] at ht
        have := canon_inj (by unfold Canon; omega) (by unfold Canon; omega) e
        omega
    · exact Finset.disjoint_empty_right _
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d12,
    Finset.card_image_of_injOn i1, Finset.card_image_of_injOn i2]
  split_ifs with he
  · rw [Finset.card_image_of_injOn (i3 he)]
  · simp

theorem two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- **Counting theorem.** The number of two-slab families of four different strict cuboids
(as shapes). -/
theorem ncard_Pat (n : ℕ) : (Pat n).ncard = (n - 4) * tri ((n - 4 + 1) / 2) := by
  rw [Pat_eq, Set.ncard_coe_finset, card_SF, card_D3]
  have h2 := card_D2 ((n - 1) / 2)
  have ht := two_mul_tri ((n - 4 + 1) / 2)
  rcases Nat.lt_or_ge n 5 with hn | hn
  · have h0 : (n - 1) / 2 ≤ 1 := by omega
    have h3 : (D2 ((n - 1) / 2)).card = 0 := by
      interval_cases (n - 1) / 2 <;> simpa using h2
    have : (n - 1) / 2 * ((n - 1) / 2) - (n - 1) / 2 = 0 := by
      interval_cases (n - 1) / 2 <;> rfl
    simp [h3, this, show n - 4 = 0 by omega]
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · -- n = 2m, h = m - 1
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      rw [show (2 * (k + 3) - 1) / 2 = k + 2 by omega] at h2 ⊢
      rw [show (2 * (k + 3) - 4 + 1) / 2 = k + 1 by omega] at ht ⊢
      simp only [show 2 * (k + 3) % 2 = 0 by omega, ↓reduceIte]
      rw [show 2 * (k + 3) - 4 = 2 * k + 2 by omega,
        show (k + 2) * (k + 2) - (k + 2) = (k + 2) * (k + 1) by
          rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring,
        show k + 2 - 2 = k by omega]
      rw [show k + 2 - 1 = k + 1 by omega] at h2
      nlinarith
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [show (2 * (k + 2) + 1 - 1) / 2 = k + 2 by omega] at h2 ⊢
      rw [show (2 * (k + 2) + 1 - 4 + 1) / 2 = k + 1 by omega] at ht ⊢
      simp only [show ¬((2 * (k + 2) + 1) % 2 = 0) by omega, ↓reduceIte]
      rw [show 2 * (k + 2) + 1 - 4 = 2 * k + 1 by omega,
        show (k + 2) * (k + 2) - (k + 2) = (k + 2) * (k + 1) by
          rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring,
        show k + 2 - 2 = k by omega]
      rw [show k + 2 - 1 = k + 1 by omega] at h2
      nlinarith

end A386884
