import A386884.Count

/-!
# OEIS A386884, part 2: every filling by four strict boxes is a two-slab filling

A *box* is what the OEIS entry calls a cuboid, placed at a particular position in the cube.
Its *shape* is its three side lengths, sorted; a strict cuboid is a box with three different
side lengths.

Boxes have integer corners and live inside the cube `[0, n)³`, which is made of `n³` unit cells.
A filling is four boxes such that every cell lies in exactly one of them.

The main result `two_slab` says: if all four boxes are strict (three different side lengths),
then the four shapes are those of a two-slab cut, i.e. they form `fam n a p q`.

Proof idea.  Look at the 8 corner cells of the cube.  A strict box that contains two corners
contains the whole edge between them and nothing more, so it contains at most two corners, and
they are adjacent.  The four "even" corners 000, 110, 101, 011 are pairwise non-adjacent, so they
lie in four different boxes; each box then also holds exactly one "odd" corner.  Hence each box
spans exactly one edge of the cube, and the four edges form a perfect matching of the cube's
corners.  There are nine such matchings.  Up to renaming the axes they are of two kinds
(`parZ`: four parallel edges; `mixZ`: two parallel edges on the bottom face and two on the top
face in the other direction), and each kind is settled by looking at a few cells.
-/

namespace A386884

/-- A box `[x0, x1) × [y0, y1) × [z0, z1)` of unit cells. -/
structure Box where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ
  z0 : ℕ
  z1 : ℕ

/-- The box is non-empty and lies inside the cube of side `n`. -/
def Box.WF (n : ℕ) (B : Box) : Prop :=
  B.x0 < B.x1 ∧ B.x1 ≤ n ∧ B.y0 < B.y1 ∧ B.y1 ≤ n ∧ B.z0 < B.z1 ∧ B.z1 ≤ n

/-- The unit cell `(x, y, z)` lies in the box. -/
def Box.Mem (B : Box) (x y z : ℕ) : Prop :=
  B.x0 ≤ x ∧ x < B.x1 ∧ B.y0 ≤ y ∧ y < B.y1 ∧ B.z0 ≤ z ∧ z < B.z1

/-- All three side lengths are different. -/
def Box.Strict (B : Box) : Prop :=
  B.x1 - B.x0 ≠ B.y1 - B.y0 ∧ B.y1 - B.y0 ≠ B.z1 - B.z0 ∧ B.x1 - B.x0 ≠ B.z1 - B.z0

/-- Sort three numbers: (smallest, middle, largest). -/
def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  (min a (min b c), max (min a b) (min (max a b) c), max a (max b c))

/-- The shape of a box: its three side lengths as an unordered (sorted) triple. -/
def Box.shape (B : Box) : ℕ × ℕ × ℕ := sort3 (B.x1 - B.x0) (B.y1 - B.y0) (B.z1 - B.z0)

/-- Four boxes fill the cube of side `n`: every cell lies in exactly one box. -/
def IsFilling (n : ℕ) (b : Fin 4 → Box) : Prop :=
  (∀ i, (b i).WF n) ∧ ∀ x y z, x < n → y < n → z < n → ∃! i, (b i).Mem x y z

/-- A filling by four strict boxes of four different shapes. -/
def Good (n : ℕ) (b : Fin 4 → Box) : Prop :=
  IsFilling n b ∧ (∀ i, (b i).Strict) ∧ Function.Injective fun i => (b i).shape

/-- The shapes of the four boxes are those of a two-slab cut. -/
def Concl (n : ℕ) (b : Fin 4 → Box) : Prop :=
  ∃ a p q, Valid n a p q ∧ (Finset.univ.image fun i => (b i).shape) = fam n a p q

/-! ## Small facts -/

theorem fin4_exhaust : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d := by decide

theorem fin4_univ {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
  ext i
  simpa using fin4_exhaust a b c d hab hac had hbc hbd hcd i

theorem sort3_n {n u v : ℕ} (hu : u ≤ n) (hv : v ≤ n) :
    sort3 u v n = sh n u v ∧ sort3 u n v = sh n u v ∧ sort3 n u v = sh n u v := by
  simp only [sort3, sh, Prod.mk.injEq]; omega

theorem shape_z {B : Box} {n u v : ℕ} (hz : B.z1 - B.z0 = n) (hx : B.x1 - B.x0 = u)
    (hy : B.y1 - B.y0 = v) (hu : u ≤ n) (hv : v ≤ n) : B.shape = sh n u v := by
  unfold Box.shape; rw [hz, hx, hy]; exact (sort3_n hu hv).1

theorem shape_y {B : Box} {n u v : ℕ} (hy : B.y1 - B.y0 = n) (hx : B.x1 - B.x0 = u)
    (hz : B.z1 - B.z0 = v) (hu : u ≤ n) (hv : v ≤ n) : B.shape = sh n u v := by
  unfold Box.shape; rw [hz, hx, hy]; exact (sort3_n hu hv).2.1

theorem shape_x {B : Box} {n u v : ℕ} (hx : B.x1 - B.x0 = n) (hy : B.y1 - B.y0 = u)
    (hz : B.z1 - B.z0 = v) (hu : u ≤ n) (hv : v ≤ n) : B.shape = sh n u v := by
  unfold Box.shape; rw [hz, hx, hy]; exact (sort3_n hu hv).2.2

theorem strict_of_shape {B : Box} {n u v : ℕ} (hs : B.Strict) (e : B.shape = sh n u v) :
    u ≠ v ∧ u ≠ n ∧ v ≠ n := by
  unfold Box.Strict at hs
  unfold Box.shape sort3 sh at e
  generalize B.x1 - B.x0 = dx at *
  generalize B.y1 - B.y0 = dy at *
  generalize B.z1 - B.z0 = dz at *
  simp only [Prod.mk.injEq] at e
  omega

/-- A strict box cannot contain two cells that are far apart in two directions. -/
theorem far_ne {n : ℕ} {b : Fin 4 → Box} (hw : ∀ i, (b i).WF n) (hs : ∀ i, (b i).Strict)
    {i j : Fin 4} {x y z x' y' z' : ℕ} (h : (b i).Mem x y z) (h' : (b j).Mem x' y' z')
    (hd : ((x + (n - 1) ≤ x' ∨ x' + (n - 1) ≤ x) ∧ (y + (n - 1) ≤ y' ∨ y' + (n - 1) ≤ y)) ∨
      ((x + (n - 1) ≤ x' ∨ x' + (n - 1) ≤ x) ∧ (z + (n - 1) ≤ z' ∨ z' + (n - 1) ≤ z)) ∨
      ((y + (n - 1) ≤ y' ∨ y' + (n - 1) ≤ y) ∧ (z + (n - 1) ≤ z' ∨ z' + (n - 1) ≤ z))) :
    i ≠ j := by
  rintro rfl
  have h1 := hw i
  have h2 := hs i
  simp only [Box.Mem, Box.WF, Box.Strict] at h h' h1 h2
  omega

theorem nfZ {n : ℕ} {B : Box} (hw : B.WF n) (hs : B.Strict) {x y : ℕ} (h : B.Mem x y 0)
    (h' : B.Mem x y (n - 1)) :
    B.z0 = 0 ∧ B.z1 = n ∧ (x = 0 → B.x0 = 0 ∧ B.x1 < n) ∧ (x = n - 1 → B.x1 = n ∧ 0 < B.x0) ∧
      (y = 0 → B.y0 = 0 ∧ B.y1 < n) ∧ (y = n - 1 → B.y1 = n ∧ 0 < B.y0) := by
  simp only [Box.Mem, Box.WF, Box.Strict] at h h' hw hs
  omega

theorem nfX {n : ℕ} {B : Box} (hw : B.WF n) (hs : B.Strict) {y z : ℕ} (h : B.Mem 0 y z)
    (h' : B.Mem (n - 1) y z) :
    B.x0 = 0 ∧ B.x1 = n ∧ (y = 0 → B.y0 = 0 ∧ B.y1 < n) ∧ (y = n - 1 → B.y1 = n ∧ 0 < B.y0) ∧
      (z = 0 → B.z0 = 0 ∧ B.z1 < n) ∧ (z = n - 1 → B.z1 = n ∧ 0 < B.z0) := by
  simp only [Box.Mem, Box.WF, Box.Strict] at h h' hw hs
  omega

theorem nfY {n : ℕ} {B : Box} (hw : B.WF n) (hs : B.Strict) {x z : ℕ} (h : B.Mem x 0 z)
    (h' : B.Mem x (n - 1) z) :
    B.y0 = 0 ∧ B.y1 = n ∧ (x = 0 → B.x0 = 0 ∧ B.x1 < n) ∧ (x = n - 1 → B.x1 = n ∧ 0 < B.x0) ∧
      (z = 0 → B.z0 = 0 ∧ B.z1 < n) ∧ (z = n - 1 → B.z1 = n ∧ 0 < B.z0) := by
  simp only [Box.Mem, Box.WF, Box.Strict] at h h' hw hs
  omega

/-- Four different boxes of a filling: every cell is in one of them, and no two overlap. -/
theorem four_setup {n : ℕ} {b : Fin 4 → Box} (hw : ∀ i, (b i).WF n)
    (hc : ∀ x y z, x < n → y < n → z < n → ∃! i, (b i).Mem x y z) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (∀ x y z, x < n → y < n → z < n →
      (b i).Mem x y z ∨ (b j).Mem x y z ∨ (b k).Mem x y z ∨ (b l).Mem x y z) ∧
    (∀ u v, u ≠ v → ∀ x y z, ¬((b u).Mem x y z ∧ (b v).Mem x y z)) := by
  constructor
  · intro x y z hx hy hz
    obtain ⟨m, hm, -⟩ := hc x y z hx hy hz
    rcases fin4_exhaust i j k l hij hik hil hjk hjl hkl m with rfl | rfl | rfl | rfl <;> tauto
  · rintro u v huv x y z ⟨h1, h2⟩
    have w := hw u
    have h1' := h1
    simp only [Box.Mem, Box.WF] at w h1'
    obtain ⟨m, -, hm⟩ := hc x y z (by omega) (by omega) (by omega)
    exact huv ((hm u h1).trans (hm v h2).symm)

/-- Assemble the conclusion from the four shapes. -/
theorem concl_of {n : ℕ} {b : Fin 4 → Box} (hs : ∀ i, (b i).Strict)
    (hinj : Function.Injective fun i => (b i).shape) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {a p q : ℕ} (ha : 0 < a) (ha' : a < n) (hp : 0 < p) (hp' : p < n) (hq : 0 < q) (hq' : q < n)
    (ei : (b i).shape = sh n a p) (ej : (b j).shape = sh n a (n - p))
    (ek : (b k).shape = sh n (n - a) q) (el : (b l).shape = sh n (n - a) (n - q)) :
    Concl n b := by
  have s1 := strict_of_shape (hs i) ei
  have s2 := strict_of_shape (hs j) ej
  have s3 := strict_of_shape (hs k) ek
  have s4 := strict_of_shape (hs l) el
  have d1 : (b i).shape ≠ (b j).shape := fun h => hij (hinj h)
  have d2 : (b i).shape ≠ (b k).shape := fun h => hik (hinj h)
  have d3 : (b i).shape ≠ (b l).shape := fun h => hil (hinj h)
  have d4 : (b j).shape ≠ (b k).shape := fun h => hjk (hinj h)
  have d5 : (b j).shape ≠ (b l).shape := fun h => hjl (hinj h)
  have d6 : (b k).shape ≠ (b l).shape := fun h => hkl (hinj h)
  rw [ei, ej] at d1
  rw [ei, ek] at d2
  rw [ei, el] at d3
  rw [ej, ek] at d4
  rw [ej, el] at d5
  rw [ek, el] at d6
  simp only [ne_eq, sh_eq_iff, true_and] at d1 d2 d3 d4 d5 d6
  refine ⟨a, p, q, ?_, ?_⟩
  · have e1 : n - a + a = n := by omega
    have e2 : n - p + p = n := by omega
    have e3 : n - q + q = n := by omega
    generalize n - a = na at *
    generalize n - p = np at *
    generalize n - q = nq at *
    unfold Valid
    refine ⟨ha, ha', hp, hp', hq, hq', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · clear d1 d2 d3 d4 d5 d6; omega
    · clear d1 d2 d3 d4 d5 d6; omega
    · clear d1 d2 d3 d4 d5 d6; omega
    · clear d1 d2 d3 d4 d5 d6; omega
    · clear d2 d3 d4 d5 d6; omega
    · clear d1 d2 d3 d4 d5; omega
    · clear d1 d4 d5 d6; omega
  · rw [fin4_univ hij hik hil hjk hjl hkl]
    simp only [Finset.image_insert, Finset.image_singleton, ei, ej, ek, el]
    rfl

/-! ## The two kinds of filling -/

theorem par_core {n : ℕ} {A B C D : Box} (wA : A.WF n) (wB : B.WF n) (wC : C.WF n)
    (wD : D.WF n)
    (cov : ∀ x y z, x < n → y < n → z < n →
      A.Mem x y z ∨ B.Mem x y z ∨ C.Mem x y z ∨ D.Mem x y z)
    (dAB : ∀ x y z, ¬(A.Mem x y z ∧ B.Mem x y z)) (dAD : ∀ x y z, ¬(A.Mem x y z ∧ D.Mem x y z))
    (dBC : ∀ x y z, ¬(B.Mem x y z ∧ C.Mem x y z)) (dAC : ∀ x y z, ¬(A.Mem x y z ∧ C.Mem x y z))
    (dBD : ∀ x y z, ¬(B.Mem x y z ∧ D.Mem x y z)) (dCD : ∀ x y z, ¬(C.Mem x y z ∧ D.Mem x y z))
    (nA : A.x0 = 0 ∧ A.y0 = 0 ∧ A.z0 = 0 ∧ A.z1 = n ∧ A.x1 < n ∧ A.y1 < n)
    (nB : B.x1 = n ∧ B.y0 = 0 ∧ B.z0 = 0 ∧ B.z1 = n ∧ 0 < B.x0 ∧ B.y1 < n)
    (nC : C.x0 = 0 ∧ C.y1 = n ∧ C.z0 = 0 ∧ C.z1 = n ∧ C.x1 < n ∧ 0 < C.y0)
    (nD : D.x1 = n ∧ D.y1 = n ∧ D.z0 = 0 ∧ D.z1 = n ∧ 0 < D.x0 ∧ 0 < D.y0) :
    A.x1 = B.x0 ∧ C.x1 = D.x0 ∧ A.y1 = C.y0 ∧ B.y1 = D.y0 ∧ (A.x1 = C.x1 ∨ A.y1 = B.y1) := by
  obtain ⟨ax0, ax1, ay0, ay1, az0, az1⟩ := A
  obtain ⟨bx0, bx1, by0, by1, bz0, bz1⟩ := B
  obtain ⟨cx0, cx1, cy0, cy1, cz0, cz1⟩ := C
  obtain ⟨dx0, dx1, dy0, dy1, dz0, dz1⟩ := D
  simp only [Box.Mem, Box.WF] at *
  have f1 : ax1 = bx0 := by
    have c := cov ax1 0 0 (by omega) (by omega) (by omega)
    have d := dAB bx0 0 0
    omega
  have f2 : cx1 = dx0 := by
    have c := cov cx1 (n - 1) 0 (by omega) (by omega) (by omega)
    have d := dCD dx0 (n - 1) 0
    omega
  have f3 : ay1 = cy0 := by
    have c := cov 0 ay1 0 (by omega) (by omega) (by omega)
    have d := dAC 0 cy0 0
    omega
  have f4 : by1 = dy0 := by
    have c := cov (n - 1) by1 0 (by omega) (by omega) (by omega)
    have d := dBD (n - 1) dy0 0
    omega
  refine ⟨f1, f2, f3, f4, ?_⟩
  have c1 := cov (ax1 - 1) ay1 0 (by omega) (by omega) (by omega)
  have c2 := cov ax1 by1 0 (by omega) (by omega) (by omega)
  have d1 := dBC ax1 ay1 0
  have d2 := dAD (ax1 - 1) by1 0
  clear cov dAB dAD dBC dAC dBD dCD
  omega

theorem mix_core {n : ℕ} {A B C D : Box} (wA : A.WF n) (wB : B.WF n) (wC : C.WF n)
    (wD : D.WF n)
    (cov : ∀ x y z, x < n → y < n → z < n →
      A.Mem x y z ∨ B.Mem x y z ∨ C.Mem x y z ∨ D.Mem x y z)
    (dAB : ∀ x y z, ¬(A.Mem x y z ∧ B.Mem x y z)) (dAD : ∀ x y z, ¬(A.Mem x y z ∧ D.Mem x y z))
    (dBC : ∀ x y z, ¬(B.Mem x y z ∧ C.Mem x y z)) (dAC : ∀ x y z, ¬(A.Mem x y z ∧ C.Mem x y z))
    (dCD : ∀ x y z, ¬(C.Mem x y z ∧ D.Mem x y z))
    (nA : A.x0 = 0 ∧ A.x1 = n ∧ A.y0 = 0 ∧ A.z0 = 0 ∧ A.y1 < n ∧ A.z1 < n)
    (nB : B.x0 = 0 ∧ B.x1 = n ∧ B.y1 = n ∧ B.z0 = 0 ∧ 0 < B.y0 ∧ B.z1 < n)
    (nC : C.y0 = 0 ∧ C.y1 = n ∧ C.x0 = 0 ∧ C.z1 = n ∧ C.x1 < n ∧ 0 < C.z0)
    (nD : D.y0 = 0 ∧ D.y1 = n ∧ D.x1 = n ∧ D.z1 = n ∧ 0 < D.x0 ∧ 0 < D.z0) :
    A.y1 = B.y0 ∧ C.x1 = D.x0 ∧ A.z1 = C.z0 ∧ A.z1 = D.z0 ∧ B.z1 = C.z0 := by
  obtain ⟨ax0, ax1, ay0, ay1, az0, az1⟩ := A
  obtain ⟨bx0, bx1, by0, by1, bz0, bz1⟩ := B
  obtain ⟨cx0, cx1, cy0, cy1, cz0, cz1⟩ := C
  obtain ⟨dx0, dx1, dy0, dy1, dz0, dz1⟩ := D
  simp only [Box.Mem, Box.WF] at *
  have g1 : ay1 = by0 := by
    have c := cov 0 ay1 0 (by omega) (by omega) (by omega)
    have d := dAB 0 by0 0
    omega
  have g2 : cx1 = dx0 := by
    have c := cov cx1 0 (n - 1) (by omega) (by omega) (by omega)
    have d := dCD dx0 0 (n - 1)
    omega
  have g3 : az1 = cz0 := by
    have c := cov 0 0 az1 (by omega) (by omega) (by omega)
    have d := dAC 0 0 cz0
    omega
  have g4 : az1 = dz0 := by
    have c := cov (n - 1) 0 az1 (by omega) (by omega) (by omega)
    have d := dAD (n - 1) 0 dz0
    omega
  have g5 : bz1 = cz0 := by
    have c := cov 0 (n - 1) bz1 (by omega) (by omega) (by omega)
    have d := dBC 0 (n - 1) cz0
    omega
  exact ⟨g1, g2, g3, g4, g5⟩

/-- Four boxes spanning the four vertical edges of the cube. -/
theorem parZ {n : ℕ} {b : Fin 4 → Box} (hg : Good n b)
    (h1 : ∃ i, (b i).Mem 0 0 0 ∧ (b i).Mem 0 0 (n - 1))
    (h2 : ∃ i, (b i).Mem (n - 1) 0 0 ∧ (b i).Mem (n - 1) 0 (n - 1))
    (h3 : ∃ i, (b i).Mem 0 (n - 1) 0 ∧ (b i).Mem 0 (n - 1) (n - 1))
    (h4 : ∃ i, (b i).Mem (n - 1) (n - 1) 0 ∧ (b i).Mem (n - 1) (n - 1) (n - 1)) :
    Concl n b := by
  obtain ⟨⟨hw, hc⟩, hs, hinj⟩ := hg
  obtain ⟨iA, a1, a2⟩ := h1
  obtain ⟨iB, b1, b2⟩ := h2
  obtain ⟨iC, c1, c2⟩ := h3
  obtain ⟨iD, d1, d2⟩ := h4
  have hAB : iA ≠ iB := far_ne hw hs a2 b1 (by omega)
  have hAC : iA ≠ iC := far_ne hw hs a2 c1 (by omega)
  have hAD : iA ≠ iD := far_ne hw hs a1 d1 (by omega)
  have hBC : iB ≠ iC := far_ne hw hs b1 c1 (by omega)
  have hBD : iB ≠ iD := far_ne hw hs b1 d2 (by omega)
  have hCD : iC ≠ iD := far_ne hw hs c1 d2 (by omega)
  obtain ⟨cov, dj⟩ := four_setup hw hc hAB hAC hAD hBC hBD hCD
  have nA := nfZ (hw iA) (hs iA) a1 a2
  have nB := nfZ (hw iB) (hs iB) b1 b2
  have nC := nfZ (hw iC) (hs iC) c1 c2
  have nD := nfZ (hw iD) (hs iD) d1 d2
  have wA := hw iA
  have wB := hw iB
  have wC := hw iC
  have wD := hw iD
  obtain ⟨f1, f2, f3, f4, f5⟩ := par_core wA wB wC wD cov (dj _ _ hAB) (dj _ _ hAD)
    (dj _ _ hBC) (dj _ _ hAC) (dj _ _ hBD) (dj _ _ hCD) (by omega) (by omega) (by omega)
    (by omega)
  simp only [Box.WF] at wA wB wC wD
  clear cov dj hc a1 a2 b1 b2 c1 c2 d1 d2
  rcases f5 with f5 | f5
  · -- first cut across x, at `x = A.x1`
    exact concl_of hs hinj hAC hAB hAD (Ne.symm hBC) hCD hBD
      (a := (b iA).x1) (p := (b iA).y1) (q := (b iB).y1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (shape_z (by omega) (by omega) (by omega) (by omega) (by omega))
      (shape_z (by omega) (by omega) (by omega) (by omega) (by omega))
      (shape_z (by omega) (by omega) (by omega) (by omega) (by omega))
      (shape_z (by omega) (by omega) (by omega) (by omega) (by omega))
  · -- first cut across y, at `y = A.y1`
    exact concl_of hs hinj hAB hAC hAD hBC hBD hCD
      (a := (b iA).y1) (p := (b iA).x1) (q := (b iC).x1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ((shape_z (by omega) (by omega) (by omega) (by omega) (by omega)).trans (sh_comm n _ _))
      ((shape_z (by omega) (by omega) (by omega) (by omega) (by omega)).trans (sh_comm n _ _))
      ((shape_z (by omega) (by omega) (by omega) (by omega) (by omega)).trans (sh_comm n _ _))
      ((shape_z (by omega) (by omega) (by omega) (by omega) (by omega)).trans (sh_comm n _ _))

/-- Two boxes along x on the bottom face, two boxes along y on the top face. -/
theorem mixZ {n : ℕ} {b : Fin 4 → Box} (hg : Good n b)
    (h1 : ∃ i, (b i).Mem 0 0 0 ∧ (b i).Mem (n - 1) 0 0)
    (h2 : ∃ i, (b i).Mem 0 (n - 1) 0 ∧ (b i).Mem (n - 1) (n - 1) 0)
    (h3 : ∃ i, (b i).Mem 0 0 (n - 1) ∧ (b i).Mem 0 (n - 1) (n - 1))
    (h4 : ∃ i, (b i).Mem (n - 1) 0 (n - 1) ∧ (b i).Mem (n - 1) (n - 1) (n - 1)) :
    Concl n b := by
  obtain ⟨⟨hw, hc⟩, hs, hinj⟩ := hg
  obtain ⟨iA, a1, a2⟩ := h1
  obtain ⟨iB, b1, b2⟩ := h2
  obtain ⟨iC, c1, c2⟩ := h3
  obtain ⟨iD, d1, d2⟩ := h4
  have hAB : iA ≠ iB := far_ne hw hs a1 b2 (by omega)
  have hAC : iA ≠ iC := far_ne hw hs a2 c1 (by omega)
  have hAD : iA ≠ iD := far_ne hw hs a1 d1 (by omega)
  have hBC : iB ≠ iC := far_ne hw hs b2 c1 (by omega)
  have hBD : iB ≠ iD := far_ne hw hs b1 d1 (by omega)
  have hCD : iC ≠ iD := far_ne hw hs c1 d2 (by omega)
  obtain ⟨cov, dj⟩ := four_setup hw hc hAB hAC hAD hBC hBD hCD
  have nA := nfX (hw iA) (hs iA) a1 a2
  have nB := nfX (hw iB) (hs iB) b1 b2
  have nC := nfY (hw iC) (hs iC) c1 c2
  have nD := nfY (hw iD) (hs iD) d1 d2
  have wA := hw iA
  have wB := hw iB
  have wC := hw iC
  have wD := hw iD
  obtain ⟨g1, g2, g3, g4, g5⟩ := mix_core wA wB wC wD cov (dj _ _ hAB) (dj _ _ hAD)
    (dj _ _ hBC) (dj _ _ hAC) (dj _ _ hCD) (by omega) (by omega) (by omega) (by omega)
  simp only [Box.WF] at wA wB wC wD
  clear cov dj hc a1 a2 b1 b2 c1 c2 d1 d2
  exact concl_of hs hinj hAB hAC hAD hBC hBD hCD
    (a := (b iA).z1) (p := (b iA).y1) (q := (b iC).x1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((shape_x (by omega) (by omega) (by omega) (by omega) (by omega)).trans (sh_comm n _ _))
    ((shape_x (by omega) (by omega) (by omega) (by omega) (by omega)).trans (sh_comm n _ _))
    ((shape_y (by omega) (by omega) (by omega) (by omega) (by omega)).trans (sh_comm n _ _))
    ((shape_y (by omega) (by omega) (by omega) (by omega) (by omega)).trans (sh_comm n _ _))

/-! ## Renaming the axes -/

/-- Rename the axes cyclically. -/
def Box.rot (B : Box) : Box := ⟨B.y0, B.y1, B.z0, B.z1, B.x0, B.x1⟩

/-- Exchange the x and y axes. -/
def Box.swap (B : Box) : Box := ⟨B.y0, B.y1, B.x0, B.x1, B.z0, B.z1⟩

theorem mem_rot {B : Box} {x y z : ℕ} : B.rot.Mem x y z ↔ B.Mem z x y := by
  simp only [Box.Mem, Box.rot]; tauto

theorem mem_swap {B : Box} {x y z : ℕ} : B.swap.Mem x y z ↔ B.Mem y x z := by
  simp only [Box.Mem, Box.swap]; tauto

theorem sort3_rot (a b c : ℕ) : sort3 b c a = sort3 a b c := by
  simp only [sort3, Prod.mk.injEq]; omega

theorem sort3_swap (a b c : ℕ) : sort3 b a c = sort3 a b c := by
  simp only [sort3, Prod.mk.injEq]; omega

theorem shape_rot (B : Box) : B.rot.shape = B.shape := sort3_rot _ _ _

theorem shape_swap (B : Box) : B.swap.shape = B.shape := sort3_swap _ _ _

theorem good_rot {n : ℕ} {b : Fin 4 → Box} (hg : Good n b) : Good n fun i => (b i).rot := by
  obtain ⟨⟨hw, hc⟩, hs, hinj⟩ := hg
  refine ⟨⟨fun i => ?_, fun x y z hx hy hz => ?_⟩, fun i => ?_, ?_⟩
  · have := hw i
    simp only [Box.WF, Box.rot] at this ⊢; omega
  · simpa only [mem_rot] using hc z x y hz hx hy
  · have := hs i
    simp only [Box.Strict, Box.rot] at this ⊢; omega
  · simpa only [shape_rot] using hinj

theorem good_swap {n : ℕ} {b : Fin 4 → Box} (hg : Good n b) : Good n fun i => (b i).swap := by
  obtain ⟨⟨hw, hc⟩, hs, hinj⟩ := hg
  refine ⟨⟨fun i => ?_, fun x y z hx hy hz => ?_⟩, fun i => ?_, ?_⟩
  · have := hw i
    simp only [Box.WF, Box.swap] at this ⊢; omega
  · simpa only [mem_swap] using hc y x z hy hx hz
  · have := hs i
    simp only [Box.Strict, Box.swap] at this ⊢; omega
  · simpa only [shape_swap] using hinj

theorem concl_rot {n : ℕ} {b : Fin 4 → Box} (h : Concl n fun i => (b i).rot) : Concl n b := by
  simpa only [Concl, shape_rot] using h

theorem concl_swap {n : ℕ} {b : Fin 4 → Box} (h : Concl n fun i => (b i).swap) :
    Concl n b := by
  simpa only [Concl, shape_swap] using h

/-! ## The structure theorem -/

/-- Find one box that contains two given corner cells, after renaming the axes back. -/
local macro "corners" : tactic =>
  `(tactic| ((try simp only [mem_rot, mem_swap]); exact ⟨_, by assumption, by assumption⟩))

/-- **Structure theorem.** Every filling of the cube by four strict boxes of four different
shapes is a two-slab filling. -/
theorem two_slab {n : ℕ} {b : Fin 4 → Box} (hg : Good n b) : Concl n b := by
  have hg' := hg
  obtain ⟨⟨hw, hc⟩, hs, hinj⟩ := hg'
  have hn : 0 < n := by
    have := hw 0
    simp only [Box.WF] at this; omega
  have ex : ∀ x y z, x < n → y < n → z < n → ∃ i, (b i).Mem x y z :=
    fun x y z hx hy hz => (hc x y z hx hy hz).exists
  have hn1 : n - 1 < n := by omega
  -- the boxes holding the eight corner cells
  obtain ⟨k000, m000⟩ := ex 0 0 0 hn hn hn
  obtain ⟨k110, m110⟩ := ex (n - 1) (n - 1) 0 hn1 hn1 hn
  obtain ⟨k101, m101⟩ := ex (n - 1) 0 (n - 1) hn1 hn hn1
  obtain ⟨k011, m011⟩ := ex 0 (n - 1) (n - 1) hn hn1 hn1
  obtain ⟨k100, m100⟩ := ex (n - 1) 0 0 hn1 hn hn
  obtain ⟨k010, m010⟩ := ex 0 (n - 1) 0 hn hn1 hn
  obtain ⟨k001, m001⟩ := ex 0 0 (n - 1) hn hn hn1
  obtain ⟨k111, m111⟩ := ex (n - 1) (n - 1) (n - 1) hn1 hn1 hn1
  -- the even corners lie in four different boxes
  have e01 : k000 ≠ k110 := far_ne hw hs m000 m110 (by omega)
  have e02 : k000 ≠ k101 := far_ne hw hs m000 m101 (by omega)
  have e03 : k000 ≠ k011 := far_ne hw hs m000 m011 (by omega)
  have e12 : k110 ≠ k101 := far_ne hw hs m110 m101 (by omega)
  have e13 : k110 ≠ k011 := far_ne hw hs m110 m011 (by omega)
  have e23 : k101 ≠ k011 := far_ne hw hs m101 m011 (by omega)
  have exh := fin4_exhaust _ _ _ _ e01 e02 e03 e12 e13 e23
  -- so do the odd corners, and no box holds two opposite corners
  have p12 : k100 ≠ k010 := far_ne hw hs m100 m010 (by omega)
  have p13 : k100 ≠ k001 := far_ne hw hs m100 m001 (by omega)
  have p14 : k100 ≠ k111 := far_ne hw hs m100 m111 (by omega)
  have p23 : k010 ≠ k001 := far_ne hw hs m010 m001 (by omega)
  have p24 : k010 ≠ k111 := far_ne hw hs m010 m111 (by omega)
  have p34 : k001 ≠ k111 := far_ne hw hs m001 m111 (by omega)
  have o1 : k100 ≠ k011 := far_ne hw hs m100 m011 (by omega)
  have o2 : k010 ≠ k101 := far_ne hw hs m010 m101 (by omega)
  have o3 : k001 ≠ k110 := far_ne hw hs m001 m110 (by omega)
  have o4 : k111 ≠ k000 := far_ne hw hs m111 m000 (by omega)
  clear hw hc hs hinj ex
  -- each odd corner shares its box with an even corner: go through all the ways
  rcases exh k100 with rfl | rfl | rfl | rfl <;> try contradiction
  all_goals (rcases exh k010 with rfl | rfl | rfl | rfl <;> try contradiction)
  all_goals (rcases exh k001 with rfl | rfl | rfl | rfl <;> try contradiction)
  all_goals (rcases exh k111 with rfl | rfl | rfl | rfl <;> try contradiction)
  all_goals first
    | exact parZ hg (by corners) (by corners) (by corners) (by corners)
    | exact concl_rot (parZ (good_rot hg) (by corners) (by corners) (by corners) (by corners))
    | exact concl_rot (concl_rot (parZ (good_rot (good_rot hg))
        (by corners) (by corners) (by corners) (by corners)))
    | exact mixZ hg (by corners) (by corners) (by corners) (by corners)
    | exact concl_rot (mixZ (good_rot hg) (by corners) (by corners) (by corners) (by corners))
    | exact concl_rot (concl_rot (mixZ (good_rot (good_rot hg))
        (by corners) (by corners) (by corners) (by corners)))
    | exact concl_swap (mixZ (good_swap hg) (by corners) (by corners) (by corners) (by corners))
    | exact concl_rot (concl_swap (mixZ (good_swap (good_rot hg))
        (by corners) (by corners) (by corners) (by corners)))
    | exact concl_rot (concl_rot (concl_swap (mixZ (good_swap (good_rot (good_rot hg)))
        (by corners) (by corners) (by corners) (by corners))))

end A386884
