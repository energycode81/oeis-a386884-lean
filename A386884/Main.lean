import A386884.Geometry

/-!
# OEIS A386884: a closed formula

`strictCount n` is the number of sets of four different strict cuboids that fill the
`n × n × n` cube.  A strict cuboid has three different side lengths, and two cuboids count as
the same when they have the same three side lengths, wherever they sit and however they are
turned.  In the code a cuboid placed in the cube is a `Box`, and its three sorted side lengths
are its `shape`, so the sets being counted are sets of shapes.  This is OEIS A386884.  The main theorem is

    strictCount n = (n - 4) * T(⌈(n - 4) / 2⌉),   T(k) = k (k + 1) / 2,

for every `n` (subtraction is cut off at 0, so the value is 0 for `n ≤ 4`).
-/

namespace A386884

/-- `T` is the set of shapes of some filling of the cube of side `n` by four strict boxes of
four different shapes. -/
def StrictFamily (n : ℕ) (T : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∃ b : Fin 4 → Box, Good n b ∧ T = Finset.univ.image fun i => (b i).shape

/-- OEIS A386884. -/
noncomputable def strictCount (n : ℕ) : ℕ := {T | StrictFamily n T}.ncard

/-- The four boxes of a two-slab cut. -/
def slab (n a p q : ℕ) : Fin 4 → Box
  | 0 => ⟨0, a, 0, p, 0, n⟩
  | 1 => ⟨0, a, p, n, 0, n⟩
  | 2 => ⟨a, n, 0, q, 0, n⟩
  | 3 => ⟨a, n, q, n, 0, n⟩

theorem forall_fin4 {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> assumption

theorem inj4 {α : Type*} {f : Fin 4 → α} (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h03 : f 0 ≠ f 3)
    (h12 : f 1 ≠ f 2) (h13 : f 1 ≠ f 3) (h23 : f 2 ≠ f 3) : Function.Injective f := by
  have key : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := by
    rw [forall_fin4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [forall_fin4] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
      first
        | exact absurd rfl h
        | assumption
        | exact Ne.symm (by assumption)
  intro i j h
  by_contra hij
  exact key i j hij h

/-- Every valid choice of cuts really is a filling. -/
theorem slab_good {n a p q : ℕ} (h : Valid n a p q) : Good n (slab n a p q) := by
  unfold Valid at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [forall_fin4]
    simp only [slab, Box.WF]; omega
  · intro x y z hx hy hz
    have hall : ∀ k : Fin 4, (slab n a p q k).Mem x y z →
        (∀ j, (slab n a p q j).Mem x y z → j = k) → ∃! i, (slab n a p q i).Mem x y z :=
      fun k hk hu => ⟨k, hk, hu⟩
    by_cases hxa : x < a
    · by_cases hyp : y < p
      · refine hall 0 (by simp only [slab, Box.Mem]; omega) ?_
        rw [forall_fin4]; simp only [slab, Box.Mem]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | trivial | omega
      · refine hall 1 (by simp only [slab, Box.Mem]; omega) ?_
        rw [forall_fin4]; simp only [slab, Box.Mem]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | trivial | omega
    · by_cases hyq : y < q
      · refine hall 2 (by simp only [slab, Box.Mem]; omega) ?_
        rw [forall_fin4]; simp only [slab, Box.Mem]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | trivial | omega
      · refine hall 3 (by simp only [slab, Box.Mem]; omega) ?_
        rw [forall_fin4]; simp only [slab, Box.Mem]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | trivial | omega
  · rw [forall_fin4]
    simp only [slab, Box.Strict]; omega
  · have s0 : (slab n a p q 0).shape = sh n a p :=
      shape_z (by simp [slab]) (by simp [slab]) (by simp [slab]) (by omega) (by omega)
    have s1 : (slab n a p q 1).shape = sh n a (n - p) :=
      shape_z (by simp [slab]) (by simp [slab]) (by simp [slab]) (by omega) (by omega)
    have s2 : (slab n a p q 2).shape = sh n (n - a) q :=
      shape_z (by simp [slab]) (by simp [slab]) (by simp [slab]) (by omega) (by omega)
    have s3 : (slab n a p q 3).shape = sh n (n - a) (n - q) :=
      shape_z (by simp [slab]) (by simp [slab]) (by simp [slab]) (by omega) (by omega)
    apply inj4 <;> simp only [s0, s1, s2, s3, ne_eq, sh_eq_iff] <;> omega

theorem slab_shapes {n a p q : ℕ} (h : Valid n a p q) :
    (Finset.univ.image fun i => (slab n a p q i).shape) = fam n a p q := by
  unfold Valid at h
  have s0 : (slab n a p q 0).shape = sh n a p :=
    shape_z (by simp [slab]) (by simp [slab]) (by simp [slab]) (by omega) (by omega)
  have s1 : (slab n a p q 1).shape = sh n a (n - p) :=
    shape_z (by simp [slab]) (by simp [slab]) (by simp [slab]) (by omega) (by omega)
  have s2 : (slab n a p q 2).shape = sh n (n - a) q :=
    shape_z (by simp [slab]) (by simp [slab]) (by simp [slab]) (by omega) (by omega)
  have s3 : (slab n a p q 3).shape = sh n (n - a) (n - q) :=
    shape_z (by simp [slab]) (by simp [slab]) (by simp [slab]) (by omega) (by omega)
  rw [fin4_univ (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  simp only [Finset.image_insert, Finset.image_singleton, s0, s1, s2, s3]
  rfl

/-- The families that come from real fillings are exactly the two-slab families. -/
theorem strictFamily_iff {n : ℕ} {T : Finset (ℕ × ℕ × ℕ)} : StrictFamily n T ↔ T ∈ Pat n := by
  constructor
  · rintro ⟨b, hg, rfl⟩
    obtain ⟨a, p, q, hv, he⟩ := two_slab hg
    exact ⟨a, p, q, hv, he⟩
  · rintro ⟨a, p, q, hv, rfl⟩
    exact ⟨slab n a p q, slab_good hv, (slab_shapes hv).symm⟩

/-- **Main theorem (OEIS A386884).** The number of sets of four different strict cuboids
(each given by its three side lengths) that fill the `n × n × n` cube is `(n - 4) * T(⌈(n - 4) / 2⌉)`. -/
theorem strictCount_eq (n : ℕ) : strictCount n = (n - 4) * tri ((n - 4 + 1) / 2) := by
  unfold strictCount
  rw [show {T | StrictFamily n T} = Pat n from Set.ext fun T => strictFamily_iff]
  exact ncard_Pat n

/-- The formula reproduces the 49 terms listed in the OEIS for `n = 1, …, 49`. -/
theorem formula_matches_oeis :
    (List.range 49).map (fun i => (i + 1 - 4) * tri ((i + 1 - 4 + 1) / 2)) =
      [0, 0, 0, 0, 1, 2, 9, 12, 30, 36, 70, 80, 135, 150, 231, 252, 364, 392, 540, 576, 765,
        810, 1045, 1100, 1386, 1452, 1794, 1872, 2275, 2366, 2835, 2940, 3480, 3600, 4216, 4352,
        5049, 5202, 5985, 6156, 7030, 7220, 8190, 8400, 9471, 9702, 10879, 11132, 12420] := by
  decide

end A386884

#print axioms A386884.strictCount_eq
