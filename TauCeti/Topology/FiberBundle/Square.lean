/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Subdivision
public import TauCeti.Topology.FiberBundle.SquareGauge
public import TauCeti.Topology.FiberBundle.UnitInterval

/-!
# `G`-bundles over the square are trivial

Let `G` be a subgroup of the self-homeomorphisms of a topological space `F`, let `p : Z → [0, 1]²`
be a map with a `G`-atlas `A`, and let `e₀` be a trivialization over the bottom edge
`[0, 1] × {0}` whose fibre identification is `G`-compatible with `A`. Then `p` is trivial as a
`G`-bundle over `[0, 1]²`, by a trivialization which agrees with `e₀` over the bottom edge and is
`G`-compatible with every member of `A`
(`TauCeti.IsStructureGroupAtlas.exists_trivialization_baseSet_eq_univ_square`).

## Strategy

By `ContinuousMap.exists_grid_subdivision_ball`, the square has a finite grid
`0 = t 0 ≤ t 1 ≤ ⋯ ≤ t n = 1` with a uniform `ε > 0` such that each cell
`[t a, t (a + 1)] × [t b, t (b + 1)]` lies in a metric ball of radius `ε` whose concentric ball
of radius `2ε` lies in the base set of an atlas member. For a fixed column `a`, the x-projections
of these balls have a common open intersection `U a` containing the whole x-interval of the column,
and the y-projections give open bands `B a b` containing the y-intervals of the rows. The rectangle
`U a × B a b` lies in the atlas member for the cell `(a, b)` (`Ucol_mul_Urow_subset`).

* **Row sweep at fixed column.** Starting from row `0`, which is gauged against `e₀` over `U a`,
  attach the rows one by one along horizontal cuts `y = t (j + 1)` using
  `Bundle.Trivialization.gauge` with the retraction `(x, y) ↦ (x, min y (t (j + 1)))`, and glue
  with `Bundle.Trivialization.glueOfEqOn` (`exists_row_trivialization`). The resulting
  trivialization has base set `U a × univ`, is `G`-compatible with `A` and agrees with `e₀` on
  the bottom edge.
* **Column sweep.** Glue the column trivializations left to right along vertical cuts
  `x = t (a + 1)` with the retraction `(x, y) ↦ (min x (t (a + 1)), y)`
  (`exists_column_trivialization`). Agreement with `e₀` on the bottom edge is preserved because
  both trivializations agree there, so the transition at a bottom point on the cut is the
  identity. After the last column the base set covers the whole square.

## Main results

* `TauCeti.IsStructureGroupAtlas.exists_trivialization_baseSet_eq_univ_square`: the `G`-bundle
  over the square is trivial, with a prescribed `G`-identification over the bottom edge.
* `TauCeti.exists_homeomorph_prod_square_of_exists_trivialization`: a locally trivial map over the
  square with an arbitrary fibre is a product, with a prescribed identification over the bottom
  edge.
* `FiberBundle.exists_homeomorph_prod_square`: the total space of every fibre bundle over the
  square is homeomorphic to `[0, 1]² × F` over the base.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §11.
-/

public section

noncomputable section

open Bundle Set Function
open Bundle.Trivialization
open scoped Topology unitInterval

namespace TauCeti

variable {F Z : Type*} [TopologicalSpace F] [TopologicalSpace Z]
  {G : Subgroup (F ≃ₜ F)} {p : Z → I × I}

/-- The `G`-compatibility predicate with every member of an atlas. -/
def CompatibleWithAtlas (G : Subgroup (F ≃ₜ F)) (A : Set (Trivialization F p))
    (e : Trivialization F p) : Prop :=
  ∀ e' ∈ A, e.IsCompatible G e'

/-- If two trivializations are `G`-compatible with every member of a `G`-atlas, then the
coordinate change between them lies in `G` over their overlap. -/
theorem coordChangeHomeomorph_mem_of_compatible
    (hA : IsStructureGroupAtlas G A) {e T : Trivialization F p}
    (he : CompatibleWithAtlas G A e) (hT : CompatibleWithAtlas G A T)
    {b : I × I} (hb : b ∈ e.baseSet ∩ T.baseSet) :
    e.coordChangeHomeomorph T hb.1 hb.2 ∈ G := by
  obtain ⟨e₀, he₀A, hb₀⟩ := hA.exists_mem_baseSet b
  have h₁ : e.coordChangeHomeomorph e₀ hb.1 hb₀ ∈ G :=
    (he e₀ he₀A).coordChangeHomeomorph_mem hb.1 hb₀
  have h₂ : T.coordChangeHomeomorph e₀ hb.2 hb₀ ∈ G :=
    (hT e₀ he₀A).coordChangeHomeomorph_mem hb.2 hb₀
  have hcomp : e.coordChangeHomeomorph T hb.1 hb.2 =
      (T.coordChangeHomeomorph e₀ hb.2 hb₀)⁻¹ * e.coordChangeHomeomorph e₀ hb.1 hb₀ := by
    ext v
    rw [Homeomorph.mul_apply, Homeomorph.inv_apply, coordChangeHomeomorph_coe]
    have hsymm : (T.coordChangeHomeomorph e₀ hb.2 hb₀).symm =
        e₀.coordChangeHomeomorph T hb₀ hb.2 := coordChangeHomeomorph_symm T e₀ hb.2 hb₀
    rw [hsymm, coordChangeHomeomorph_coe, coordChangeHomeomorph_coe]
    exact (coordChange_coordChange e e₀ T hb.1 hb₀ v).symm
  rw [hcomp]
  exact G.mul_mem (G.inv_mem h₂) h₁

/-- Two trivializations which agree on the fibre over a base point have trivial coordinate change
there. -/
theorem coordChange_eq_id_of_eqOn_fibre {e₁ e₂ : Trivialization F p} {b : I × I}
    (hb₁ : b ∈ e₁.baseSet) (h : EqOn e₁ e₂ (p ⁻¹' {b})) :
    e₁.coordChange e₂ b = id := by
  funext v
  change (e₂ (e₁.toOpenPartialHomeomorph.symm (b, v))).2 = v
  have hz : e₁.toOpenPartialHomeomorph.symm (b, v) ∈ p ⁻¹' {b} := by
    rw [mem_preimage, e₁.proj_symm_apply' hb₁]
    rfl
  rw [← h hz, e₁.apply_symm_apply' hb₁]

/-- The gauge of a trivialization against another one with a retraction which fixes a base point
agrees with the target trivialization at that base point. -/
theorem gauge_eq_of_retraction_fibre {e T : Trivialization F p} {V : Set (I × I)}
    {hVopen : IsOpen V} {hV : V ⊆ e.baseSet} {r : I × I → I × I} {hr : Continuous r}
    {hrV : ∀ b ∈ V, r b ∈ e.baseSet ∩ T.baseSet} {b : I × I} (hb : b ∈ V)
    (hfix : r b = b) {z : Z} (hz : p z = b) :
    e.gauge T V hVopen hV r hr hrV z = T z := by
  subst hz
  exact e.gauge_eq_of_retraction T V hVopen hV r hr hrV hb hfix

/-! ### A grid of the square -/

section Grid

/-- The common open x-neighborhood of the `a`-th column: the intersection of the x-balls of the
cell centers in that column. -/
def Ucol (n : ℕ) (ε : ℝ) (xCell : Fin n → Fin n → I × I) (a : Fin n) : Set I :=
  {x : I | ∀ b : Fin n, dist x (xCell a b).1 < 2 * ε}

/-- The open y-band of the cell `(a, b)`: the y-ball of its center. -/
def Urow (n : ℕ) (ε : ℝ) (xCell : Fin n → Fin n → I × I) (a b : Fin n) : Set I :=
  {y : I | dist y (xCell a b).2 < 2 * ε}

variable {n : ℕ} {ε : ℝ} {xCell : Fin n → Fin n → I × I}

/-- The common x-neighbourhood `Ucol` is open: it is a finite intersection of open balls. -/
theorem isOpen_Ucol (a : Fin n) : IsOpen (Ucol n ε xCell a) := by
  have h : Ucol n ε xCell a = ⋂ b : Fin n, {x : I | dist x (xCell a b).1 < 2 * ε} := by
    ext x
    simp [Ucol]
  rw [h]
  exact isOpen_iInter_of_finite fun b =>
    isOpen_lt (continuous_id.dist continuous_const) continuous_const

/-- The y-band `Urow` is open: it is a ball in `I`. -/
theorem isOpen_Urow (a b : Fin n) : IsOpen (Urow n ε xCell a b) :=
  isOpen_lt (continuous_id.dist continuous_const) continuous_const

/-- The first coordinate is 1-Lipschitz for the product metric: `dist p z.1 ≤ dist (p, q) z`. -/
theorem dist_fst_le (p q : I) (z : I × I) :
    dist p z.1 ≤ dist (p, q) z := by
  rw [Prod.dist_eq]
  exact le_max_left _ _

/-- The second coordinate is 1-Lipschitz for the product metric: `dist q z.2 ≤ dist (p, q) z`. -/
theorem dist_snd_le (p q : I) (z : I × I) :
    dist q z.2 ≤ dist (p, q) z := by
  rw [Prod.dist_eq]
  exact le_max_right _ _

variable {t : ℕ → I}
variable {hmono : Monotone t} {hε : 0 < ε}
variable {hcell : ∀ a b : Fin n,
  Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1)) ⊆ Metric.ball (xCell a b) ε}

include hmono hε hcell

omit hε hcell in
/-- The mesh times are nondecreasing: `t a ≤ t (a + 1)`. -/
theorem t_le_succ (a : Fin n) : t a ≤ t (a + 1) :=
  hmono (Nat.le_succ _)

/-- Every point of the closed x-interval of column `a` lies in `Ucol a`. -/
theorem mem_Ucol_of_mem_cell (a : Fin n) {x : I}
    (hx : x ∈ Icc (t a) (t (a + 1))) : x ∈ Ucol n ε xCell a := by
  intro b
  have hmem : (x, t b) ∈ Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1)) :=
    ⟨hx, ⟨le_rfl, hmono (Nat.le_succ _)⟩⟩
  have hd : dist (x, t b) (xCell a b) < ε := by
    simpa only [Metric.mem_ball] using hcell a b hmem
  exact (dist_fst_le x (t b) (xCell a b)).trans_lt (hd.trans (by linarith))

omit hε in
/-- A point within `ε` of the left endpoint of a column lies in `Ucol`. -/
theorem mem_Ucol_of_dist_left (a : Fin n) {x : I}
    (hx : dist x (t a) < ε) : x ∈ Ucol n ε xCell a := by
  intro b
  have hmem : (t a, t b) ∈ Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1)) :=
    ⟨⟨le_rfl, hmono (Nat.le_succ _)⟩, ⟨le_rfl, hmono (Nat.le_succ _)⟩⟩
  have hd : dist (t a, t b) (xCell a b) < ε := by
    simpa only [Metric.mem_ball] using hcell a b hmem
  have hd' : dist (t a) (xCell a b).1 < ε :=
    (dist_fst_le (t a) (t b) (xCell a b)).trans_lt hd
  exact (dist_triangle x (t a) (xCell a b).1).trans_lt (by linarith)

omit hε in
/-- A point within `ε` of the right endpoint of a column lies in `Ucol`. -/
theorem mem_Ucol_of_dist_right (a : Fin n) {x : I}
    (hx : dist x (t (a + 1)) < ε) : x ∈ Ucol n ε xCell a := by
  intro b
  have hmem : (t (a + 1), t b) ∈ Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1)) :=
    ⟨⟨hmono (Nat.le_succ _), le_rfl⟩, ⟨le_rfl, hmono (Nat.le_succ _)⟩⟩
  have hd : dist (t (a + 1), t b) (xCell a b) < ε := by
    simpa only [Metric.mem_ball] using hcell a b hmem
  have hd' : dist (t (a + 1)) (xCell a b).1 < ε :=
    (dist_fst_le (t (a + 1)) (t b) (xCell a b)).trans_lt hd
  exact (dist_triangle x (t (a + 1)) (xCell a b).1).trans_lt (by linarith)

/-- Every point of the closed y-interval of row `b` lies in `Urow a b`. -/
theorem mem_Urow_of_mem_cell (a b : Fin n) {y : I}
    (hy : y ∈ Icc (t b) (t (b + 1))) : y ∈ Urow n ε xCell a b := by
  have hmem : (t a, y) ∈ Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1)) :=
    ⟨⟨le_rfl, hmono (Nat.le_succ _)⟩, hy⟩
  have hd : dist (t a, y) (xCell a b) < ε := by
    simpa only [Metric.mem_ball] using hcell a b hmem
  exact (dist_snd_le (t a) y (xCell a b)).trans_lt (hd.trans (by linarith))

omit hε in
/-- A point within `ε` of the lower endpoint of a row lies in `Urow`. -/
theorem mem_Urow_of_dist_left (a b : Fin n) {y : I}
    (hy : dist y (t b) < ε) : y ∈ Urow n ε xCell a b := by
  have hmem : (t a, t b) ∈ Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1)) :=
    ⟨⟨le_rfl, hmono (Nat.le_succ _)⟩, ⟨le_rfl, hmono (Nat.le_succ _)⟩⟩
  have hd : dist (t a, t b) (xCell a b) < ε := by
    simpa only [Metric.mem_ball] using hcell a b hmem
  have hd' : dist (t b) (xCell a b).2 < ε :=
    (dist_snd_le (t a) (t b) (xCell a b)).trans_lt hd
  exact (dist_triangle y (t b) (xCell a b).2).trans_lt (by linarith)

omit hε in
/-- A point within `ε` of the upper endpoint of a row lies in `Urow`. -/
theorem mem_Urow_of_dist_right (a b : Fin n) {y : I}
    (hy : dist y (t (b + 1)) < ε) : y ∈ Urow n ε xCell a b := by
  have hmem : (t a, t (b + 1)) ∈ Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1)) :=
    ⟨⟨le_rfl, hmono (Nat.le_succ _)⟩, ⟨hmono (Nat.le_succ _), le_rfl⟩⟩
  have hd : dist (t a, t (b + 1)) (xCell a b) < ε := by
    simpa only [Metric.mem_ball] using hcell a b hmem
  have hd' : dist (t (b + 1)) (xCell a b).2 < ε :=
    (dist_snd_le (t a) (t (b + 1)) (xCell a b)).trans_lt hd
  exact (dist_triangle y (t (b + 1)) (xCell a b).2).trans_lt (by linarith)

/-- `Ucol a` contains the half-open interval `[t a, t (a + 1) + ε)`. -/
theorem Ucol_contains_Ico_add (a : Fin n) :
    {x : I | (t a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (t (a + 1) : ℝ) + ε} ⊆
      Ucol n ε xCell a := by
  intro x hx
  rcases le_total (x : ℝ) (t (a + 1) : ℝ) with hxa | hxa
  · exact mem_Ucol_of_mem_cell (hmono := hmono) (hε := hε) (hcell := hcell) a ⟨hx.1, hxa⟩
  · have hdist : dist x (t (a + 1)) = (x : ℝ) - (t (a + 1) : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      rw [abs_of_nonneg (by linarith)]
    exact mem_Ucol_of_dist_right (hmono := hmono) (hcell := hcell) a
      (by rw [hdist]; linarith [hx.2])

/-- `Urow a b` contains the half-open interval `[t b, t (b + 1) + ε)`. -/
theorem Urow_contains_Ico_add (a b : Fin n) :
    {y : I | (t b : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) < (t (b + 1) : ℝ) + ε} ⊆
      Urow n ε xCell a b := by
  intro y hy
  rcases le_total (y : ℝ) (t (b + 1) : ℝ) with hyb | hyb
  · exact mem_Urow_of_mem_cell (hmono := hmono) (hε := hε) (hcell := hcell) a b ⟨hy.1, hyb⟩
  · have hdist : dist y (t (b + 1)) = (y : ℝ) - (t (b + 1) : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      rw [abs_of_nonneg (by linarith)]
    exact mem_Urow_of_dist_right (hmono := hmono) (hcell := hcell) a b
      (by rw [hdist]; linarith [hy.2])

/-- The left endpoint of column `a` lies in `Ucol a`. -/
theorem t_mem_Ucol_left (a : Fin n) : t a ∈ Ucol n ε xCell a :=
  mem_Ucol_of_mem_cell (hmono := hmono) (hε := hε) (hcell := hcell) a
    ⟨le_rfl, t_le_succ (hmono := hmono) a⟩

/-- The right endpoint of column `a` lies in `Ucol a`. -/
theorem t_mem_Ucol_right (a : Fin n) : t (a + 1) ∈ Ucol n ε xCell a :=
  mem_Ucol_of_mem_cell (hmono := hmono) (hε := hε) (hcell := hcell) a
    ⟨t_le_succ (hmono := hmono) a, le_rfl⟩

/-- The lower endpoint of row `b` lies in `Urow a b`. -/
theorem t_mem_Urow_left (a b : Fin n) : t b ∈ Urow n ε xCell a b :=
  mem_Urow_of_mem_cell (hmono := hmono) (hε := hε) (hcell := hcell) a b
    ⟨le_rfl, t_le_succ (hmono := hmono) b⟩

/-- The upper endpoint of row `b` lies in `Urow a b`. -/
theorem t_mem_Urow_right (a b : Fin n) : t (b + 1) ∈ Urow n ε xCell a b :=
  mem_Urow_of_mem_cell (hmono := hmono) (hε := hε) (hcell := hcell) a b
    ⟨t_le_succ (hmono := hmono) b, le_rfl⟩

omit hmono hε hcell in
/-- `Ucol a` is closed under binary minima. -/
theorem min_mem_Ucol {a : Fin n} {x y : I}
    (hx : x ∈ Ucol n ε xCell a) (hy : y ∈ Ucol n ε xCell a) :
    min x y ∈ Ucol n ε xCell a := by
  by_cases h : x ≤ y
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right (le_of_lt (not_le.mp h))] using hy

omit hmono hε hcell in
/-- `Urow a b` is closed under binary minima. -/
theorem min_mem_Urow {a b : Fin n} {x y : I}
    (hx : x ∈ Urow n ε xCell a b) (hy : y ∈ Urow n ε xCell a b) :
    min x y ∈ Urow n ε xCell a b := by
  by_cases h : x ≤ y
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right (le_of_lt (not_le.mp h))] using hy

omit hmono hε hcell in
/-- `0` is the least element of the unit interval. -/
theorem zero_le_I (x : I) : (0 : I) ≤ x :=
  by simp

omit hmono hε hcell in
/-- The real value of a point of the unit interval is nonnegative. -/
theorem zero_le_I_real (x : I) : (0 : ℝ) ≤ (x : ℝ) :=
  x.property.1

end Grid

/-! ### Helper lemmas for atlas compatibility -/

section CompatibleWithAtlas

variable {G : Subgroup (F ≃ₜ F)} {A : Set (Trivialization F p)}

/-- Every member of a `G`-atlas is compatible with every member of the atlas. -/
theorem compatibleWithAtlas_of_mem (hA : IsStructureGroupAtlas G A)
    {e : Trivialization F p} (heA : e ∈ A) : CompatibleWithAtlas G A e :=
  fun e' he' => hA.isCompatible e heA e' he'

/-- Restriction of a trivialization to an open set preserves compatibility with an atlas. -/
theorem CompatibleWithAtlas.restrOpen {e : Trivialization F p}
    (he : CompatibleWithAtlas G A e) (s : Set (I × I)) (hs : IsOpen s) :
    CompatibleWithAtlas G A (e.restrOpen s hs) := by
  intro e'' he''
  rw [isCompatible_iff]
  intro b hb hb''
  have hbT : b ∈ e.baseSet := hb.1
  have hEq : EqOn (e.restrOpen s hs) e (p ⁻¹' {b}) := by
    intro z _
    exact congrFun (e.coe_restrOpen s hs) z
  have hc := coordChange_eq_of_eqOn (e.restrOpen s hs) e e'' hb hbT hEq
  convert (he e'' he'').coordChangeHomeomorph_mem hbT hb'' using 1
  ext v
  exact congrFun hc v

end CompatibleWithAtlas

/-! ### Row and column sweeps -/

section RowCol

variable {n : ℕ} {t : ℕ → I} {ε : ℝ} {xCell : Fin n → Fin n → I × I}
variable {eCell : Fin n → Fin n → Trivialization F p}
variable {hmono : Monotone t}
variable {hε : 0 < ε}
variable {hcell : ∀ a b : Fin n,
  Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1)) ⊆ Metric.ball (xCell a b) ε}
variable {hbaseCell : ∀ a b : Fin n,
  Ucol n ε xCell a ×ˢ Urow n ε xCell a b ⊆ (eCell a b).baseSet}
variable {G : Subgroup (F ≃ₜ F)} {A : Set (Trivialization F p)} {e₀ : Trivialization F p}
variable {heCell : ∀ a b : Fin n, eCell a b ∈ A}
variable {hA : IsStructureGroupAtlas G A}
variable {h₀ : (univ : Set I) ×ˢ ({0} : Set I) ⊆ e₀.baseSet}
variable {he₀ : CompatibleWithAtlas G A e₀}

include hmono hε hcell hbaseCell heCell hA h₀ he₀

/-- The first row of a column is gauged directly against `e₀`: with the retraction to the bottom
edge, the gauge agrees with `e₀` there. -/
theorem exists_row_zero (a : Fin n) (hn : 0 < n) (ht0 : t 0 = 0) :
    ∃ T : Trivialization F p,
      CompatibleWithAtlas G A T ∧
      (∀ z, p z ∈ T.baseSet → (p z).2 = 0 → T z = e₀ z) ∧
      Ucol n ε xCell a ×ˢ {y : I | (y : ℝ) < (t 1 : ℝ) + ε} ⊆ T.baseSet ∧
      T.baseSet ⊆ Ucol n ε xCell a ×ˢ univ := by
  let b0 : Fin n := ⟨0, hn⟩
  let V : Set (I × I) := Ucol n ε xCell a ×ˢ Urow n ε xCell a b0
  have hVopen : IsOpen V := (isOpen_Ucol (n := n) (ε := ε) (xCell := xCell) a).prod
    (isOpen_Urow (n := n) (ε := ε) (xCell := xCell) a b0)
  have hV : V ⊆ (eCell a b0).baseSet := hbaseCell a b0
  let r : I × I → I × I := fun q => (q.1, min q.2 (0 : I))
  have hr : Continuous r := continuous_fst.prodMk (continuous_snd.min continuous_const)
  have hzeroUrow : (0 : I) ∈ Urow n ε xCell a b0 := by
    have h := t_mem_Urow_left (hmono := hmono) (hε := hε) (hcell := hcell) a b0
    simpa only [b0, ht0] using h
  have hrV : ∀ q ∈ V, r q ∈ (eCell a b0).baseSet ∩ e₀.baseSet := by
    intro q hq
    have hqV : r q ∈ V := by
      refine ⟨hq.1, ?_⟩
      change min q.2 (0 : I) ∈ Urow n ε xCell a b0
      rw [min_eq_right (zero_le_I q.2)]
      exact hzeroUrow
    refine ⟨hV hqV, ?_⟩
    have hr2 : (r q).2 = (0 : I) := by
      change min q.2 (0 : I) = 0
      exact min_eq_right (zero_le_I q.2)
    exact h₀ ⟨mem_univ _, hr2⟩
  let e' := (eCell a b0).gauge e₀ V hVopen hV r hr hrV
  have he'_base : e'.baseSet = V :=
    gauge_baseSet (eCell a b0) e₀ V hVopen hV r hr hrV
  have he' : CompatibleWithAtlas G A e' := by
    intro e'' he''
    refine IsCompatible.gauge (he := (compatibleWithAtlas_of_mem hA (heCell a b0)) e'' he'')
      V hVopen hV r hr hrV ?_
    intro q hq
    exact coordChangeHomeomorph_mem_of_compatible (hA := hA)
      (compatibleWithAtlas_of_mem hA (heCell a b0)) he₀ (hrV q hq)
  refine ⟨e', he', ?_, ?_, ?_⟩
  · intro z hz hy
    have hzV : p z ∈ V := by rwa [he'_base] at hz
    have hfix : r (p z) = p z := by
      rcases h : p z with ⟨x, y⟩
      have hy' : y = (0 : I) := by simpa [h] using hy
      simp [r, hy']
    exact (eCell a b0).gauge_eq_of_retraction e₀ V hVopen hV r hr hrV hzV hfix
  · intro q hq
    rw [he'_base]
    refine ⟨hq.1, ?_⟩
    have hq02 : (t b0 : ℝ) ≤ (q.2 : ℝ) := by
      have h0 : t b0 = (0 : I) := by simpa only [b0] using ht0
      rw [h0]
      exact q.2.property.1
    have hq12 : (q.2 : ℝ) < (t (b0 + 1) : ℝ) + ε := by
      simpa [b0] using hq.2
    exact Urow_contains_Ico_add (hmono := hmono) (hε := hε) (hcell := hcell) a b0
      ⟨hq02, hq12⟩
  · intro q hq
    rw [he'_base] at hq
    exact ⟨hq.1, mem_univ _⟩

omit h₀ he₀ in
/-- Attach row `j` of a column to the trivialization `T` over the previous rows. -/
theorem attach_row (a : Fin n) (j : ℕ) (hj : j < n)
    (T : Trivialization F p) (hT_compat : CompatibleWithAtlas G A T)
    (hT_bottom : ∀ z, p z ∈ T.baseSet → (p z).2 = 0 → T z = e₀ z)
    (hT_cover : Ucol n ε xCell a ×ˢ {y : I | (y : ℝ) < (t j : ℝ) + ε} ⊆ T.baseSet)
    (hT_sub : T.baseSet ⊆ Ucol n ε xCell a ×ˢ univ) :
    ∃ T' : Trivialization F p,
      CompatibleWithAtlas G A T' ∧
      (∀ z, p z ∈ T'.baseSet → (p z).2 = 0 → T' z = e₀ z) ∧
      Ucol n ε xCell a ×ˢ {y : I | (y : ℝ) < (t (j + 1) : ℝ) + ε} ⊆ T'.baseSet ∧
      T'.baseSet ⊆ Ucol n ε xCell a ×ˢ univ := by
  let b : Fin n := ⟨j, hj⟩
  let V : Set (I × I) := Ucol n ε xCell a ×ˢ Urow n ε xCell a b
  have hVopen : IsOpen V := (isOpen_Ucol (n := n) (ε := ε) (xCell := xCell) a).prod
    (isOpen_Urow (n := n) (ε := ε) (xCell := xCell) a b)
  have hV : V ⊆ (eCell a b).baseSet := hbaseCell a b
  let r : I × I → I × I := fun q => (q.1, min q.2 (t j))
  have hr : Continuous r := continuous_fst.prodMk (continuous_snd.min continuous_const)
  have hcut_mem : t j ∈ Urow n ε xCell a b := by
    simpa only [b] using t_mem_Urow_left (hmono := hmono) (hε := hε) (hcell := hcell) a b
  have hrV : ∀ q ∈ V, r q ∈ (eCell a b).baseSet ∩ T.baseSet := by
    intro q hq
    have hmin : min q.2 (t j) ∈ Urow n ε xCell a b :=
      min_mem_Urow (a := a) (b := b) hq.2 hcut_mem
    have hqV : r q ∈ V := ⟨hq.1, hmin⟩
    refine ⟨hV hqV, ?_⟩
    refine hT_cover ⟨hq.1, ?_⟩
    change ((min q.2 (t j) : I) : ℝ) < (t j : ℝ) + ε
    have hle : ((min q.2 (t j) : I) : ℝ) ≤ (t j : ℝ) := min_le_right q.2 (t j)
    linarith [hε]
  let e' := (eCell a b).gauge T V hVopen hV r hr hrV
  have he'_base : e'.baseSet = V :=
    gauge_baseSet (eCell a b) T V hVopen hV r hr hrV
  have he' : CompatibleWithAtlas G A e' := by
    intro e'' he''
    refine IsCompatible.gauge (he := (compatibleWithAtlas_of_mem hA (heCell a b)) e'' he'')
      V hVopen hV r hr hrV ?_
    intro q hq
    exact coordChangeHomeomorph_mem_of_compatible (hA := hA)
      (compatibleWithAtlas_of_mem hA (heCell a b)) hT_compat (hrV q hq)
  let T' : Trivialization F p := T.restrOpen {q : I × I | q.2 < t j}
    (isOpen_lt continuous_snd continuous_const)
  have hT'_base : T'.baseSet = T.baseSet ∩ {q : I × I | q.2 < t j} :=
    restrOpen_baseSet T {q : I × I | q.2 < t j} (isOpen_lt continuous_snd continuous_const)
  have hT'_compat : CompatibleWithAtlas G A T' := CompatibleWithAtlas.restrOpen hT_compat _ _
  have hEq : EqOn T' e' (p ⁻¹' (T'.baseSet ∩ e'.baseSet)) := by
    intro z hz
    have hzT' : p z ∈ T.baseSet ∩ {q : I × I | q.2 < t j} := by
      have h := hz.1
      rwa [hT'_base] at h
    have hzV : p z ∈ V := by
      have h := hz.2
      rwa [he'_base] at h
    have hzy : (p z).2 < t j := hzT'.2
    have hfix : r (p z) = p z := by
      rcases h : p z with ⟨x, y⟩
      have hy' : y < t j := by simpa [h] using hzy
      simp [r, min_eq_left (le_of_lt hy')]
    have hT'z : T' z = T z := congrFun (T.coe_restrOpen {q : I × I | q.2 < t j}
      (isOpen_lt continuous_snd continuous_const)) z
    rw [hT'z]
    exact ((eCell a b).gauge_eq_of_retraction T V hVopen hV r hr hrV hzV hfix).symm
  let Tnew := glueOfEqOn T' e' hEq
  have hTnew_base : Tnew.baseSet = T'.baseSet ∪ e'.baseSet := glueOfEqOn_baseSet T' e' hEq
  have hTnew_compat : CompatibleWithAtlas G A Tnew := by
    intro e'' he''
    exact IsCompatible.glueOfEqOn hEq (hT'_compat e'' he'') (he' e'' he'')
  refine ⟨Tnew, hTnew_compat, ?_, ?_, ?_⟩
  · intro z hz hy
    have hzU : p z ∈ T'.baseSet ∪ e'.baseSet := by rwa [hTnew_base] at hz
    rw [Set.mem_union] at hzU
    rcases hzU with hzT' | hze'
    · rw [glueOfEqOn_apply_left T' e' hEq hzT']
      have hzT : p z ∈ T.baseSet := by
        have h := hzT'
        rw [hT'_base] at h
        exact h.1
      exact hT_bottom z hzT hy
    · rw [glueOfEqOn_apply_right T' e' hEq hze']
      have hze'V : p z ∈ V := by rwa [he'_base] at hze'
      have hfix : r (p z) = p z := by
        rcases h : p z with ⟨x, y⟩
        have hy' : y = (0 : I) := by simpa [h] using hy
        simp [r, hy']
      have hze'' : (eCell a b).gauge T V hVopen hV r hr hrV z = T z :=
        (eCell a b).gauge_eq_of_retraction T V hVopen hV r hr hrV hze'V hfix
      rw [hze'']
      have hzT : p z ∈ T.baseSet := by
        refine hT_cover ⟨hze'V.1, ?_⟩
        rw [hy]
        change ((0 : I) : ℝ) < (t j : ℝ) + ε
        have h0 : ((0 : I) : ℝ) = 0 := rfl
        rw [h0]
        linarith [zero_le_I_real (t j), hε]
      exact hT_bottom z hzT hy
  · intro q hq
    rw [hTnew_base, Set.mem_union]
    by_cases hlt : (q.2 : ℝ) < (t j : ℝ)
    · left
      rw [hT'_base]
      refine ⟨hT_cover ⟨hq.1, ?_⟩, hlt⟩
      change (q.2 : ℝ) < (t j : ℝ) + ε
      linarith [hlt, hε]
    · have hqUrow : q.2 ∈ Urow n ε xCell a b :=
        Urow_contains_Ico_add (hmono := hmono) (hε := hε) (hcell := hcell) a b
          ⟨by simpa only [b] using le_of_not_gt hlt, by simpa [b] using hq.2⟩
      right
      rw [he'_base]
      exact ⟨hq.1, hqUrow⟩
  · intro q hq
    have hqU : q ∈ T'.baseSet ∪ e'.baseSet := by rwa [hTnew_base] at hq
    rw [Set.mem_union] at hqU
    rcases hqU with hqT' | hqe'
    · have hqT : q ∈ T.baseSet := by
        have h := hqT'
        rw [hT'_base] at h
        exact h.1
      exact hT_sub hqT
    · have hqe : q ∈ V := by rwa [he'_base] at hqe'
      exact ⟨hqe.1, mem_univ _⟩

/-- **Row sweep.** The cell trivializations of a fixed column glue to a trivialization over
`Ucol a × univ` which agrees with `e₀` on the bottom edge. -/
theorem exists_column (a : Fin n) (hn : 0 < n) (ht0 : t 0 = 0) (htn : t n = 1) :
    ∃ T : Trivialization F p,
      CompatibleWithAtlas G A T ∧
      (∀ z, p z ∈ T.baseSet → (p z).2 = 0 → T z = e₀ z) ∧
      T.baseSet = Ucol n ε xCell a ×ˢ univ := by
  have hstep : ∀ m, 1 ≤ m → m ≤ n →
      ∃ T : Trivialization F p,
        CompatibleWithAtlas G A T ∧
        (∀ z, p z ∈ T.baseSet → (p z).2 = 0 → T z = e₀ z) ∧
        Ucol n ε xCell a ×ˢ {y : I | (y : ℝ) < (t m : ℝ) + ε} ⊆ T.baseSet ∧
        T.baseSet ⊆ Ucol n ε xCell a ×ˢ univ := by
    intro m hm
    refine Nat.le_induction ?base ?step m hm
    · intro _
      exact exists_row_zero (hmono := hmono) (hε := hε) (hcell := hcell)
        (hbaseCell := hbaseCell) (heCell := heCell) (hA := hA) (h₀ := h₀) (he₀ := he₀)
        a hn ht0
    · intro k _hk ih hkn
      obtain ⟨T, hcomp, hbot, hcov, hsub⟩ := ih (Nat.le_of_succ_le hkn)
      exact attach_row (hmono := hmono) (hε := hε) (hcell := hcell) (hbaseCell := hbaseCell)
        (heCell := heCell) (hA := hA) a k (Nat.lt_of_succ_le hkn) T hcomp hbot hcov hsub
  obtain ⟨T, hcomp, hbot, hcov, hsub⟩ := hstep n hn le_rfl
  have hcover : Ucol n ε xCell a ×ˢ (univ : Set I) ⊆ T.baseSet := by
    intro q hq
    refine hcov ⟨hq.1, ?_⟩
    have hy1 : (q.2 : ℝ) ≤ 1 := q.2.property.2
    have h1 : (t n : ℝ) = 1 := by simpa using congrArg (fun x : I => (x : ℝ)) htn
    change (q.2 : ℝ) < (t n : ℝ) + ε
    linarith [hε, hy1]
  exact ⟨T, hcomp, hbot, Subset.antisymm hsub hcover⟩

omit hbaseCell heCell h₀ he₀ in
/-- Attach the next column to a trivialization over the columns to the left. -/
theorem attach_column (i : ℕ) (hi : i < n)
    (T : Trivialization F p) (hT_compat : CompatibleWithAtlas G A T)
    (hT_bottom : ∀ z, p z ∈ T.baseSet → (p z).2 = 0 → T z = e₀ z)
    (hT_cover : {x : I | (x : ℝ) < (t i : ℝ) + ε} ×ˢ (univ : Set I) ⊆ T.baseSet)
    (Ti : Trivialization F p) (hTi_compat : CompatibleWithAtlas G A Ti)
    (hTi_bottom : ∀ z, p z ∈ Ti.baseSet → (p z).2 = 0 → Ti z = e₀ z)
    (hTi_base : Ti.baseSet = Ucol n ε xCell ⟨i, hi⟩ ×ˢ univ) :
    ∃ T' : Trivialization F p,
      CompatibleWithAtlas G A T' ∧
      (∀ z, p z ∈ T'.baseSet → (p z).2 = 0 → T' z = e₀ z) ∧
      {x : I | (x : ℝ) < (t (i + 1) : ℝ) + ε} ×ˢ (univ : Set I) ⊆ T'.baseSet := by
  let a : Fin n := ⟨i, hi⟩
  let V : Set (I × I) := Ucol n ε xCell a ×ˢ univ
  have hVopen : IsOpen V := (isOpen_Ucol (n := n) (ε := ε) (xCell := xCell) a).prod isOpen_univ
  have hV : V ⊆ Ti.baseSet := by rw [hTi_base]
  let r : I × I → I × I := fun q => (min q.1 (t i), q.2)
  have hr : Continuous r := (continuous_fst.min continuous_const).prodMk continuous_snd
  have hcut_mem : t i ∈ Ucol n ε xCell a := by
    simpa only [a] using t_mem_Ucol_left (hmono := hmono) (hε := hε) (hcell := hcell) a
  have hrV : ∀ q ∈ V, r q ∈ Ti.baseSet ∩ T.baseSet := by
    intro q hq
    have hmin : min q.1 (t i) ∈ Ucol n ε xCell a :=
      min_mem_Ucol (a := a) hq.1 hcut_mem
    have hqV : r q ∈ V := ⟨hmin, mem_univ _⟩
    refine ⟨hV hqV, ?_⟩
    refine hT_cover ⟨?_, mem_univ _⟩
    change ((min q.1 (t i) : I) : ℝ) < (t i : ℝ) + ε
    have hle : ((min q.1 (t i) : I) : ℝ) ≤ (t i : ℝ) := min_le_right q.1 (t i)
    linarith [hε]
  let e' := Ti.gauge T V hVopen hV r hr hrV
  have he'_base : e'.baseSet = V := gauge_baseSet Ti T V hVopen hV r hr hrV
  have he' : CompatibleWithAtlas G A e' := by
    intro e'' he''
    refine IsCompatible.gauge (he := hTi_compat e'' he'') V hVopen hV r hr hrV ?_
    intro q hq
    exact coordChangeHomeomorph_mem_of_compatible (hA := hA) hTi_compat hT_compat (hrV q hq)
  let T' : Trivialization F p := T.restrOpen {q : I × I | q.1 < t i}
    (isOpen_lt continuous_fst continuous_const)
  have hT'_base : T'.baseSet = T.baseSet ∩ {q : I × I | q.1 < t i} :=
    restrOpen_baseSet T {q : I × I | q.1 < t i} (isOpen_lt continuous_fst continuous_const)
  have hT'_compat : CompatibleWithAtlas G A T' := CompatibleWithAtlas.restrOpen hT_compat _ _
  have hEq : EqOn T' e' (p ⁻¹' (T'.baseSet ∩ e'.baseSet)) := by
    intro z hz
    have hzT' : p z ∈ T.baseSet ∩ {q : I × I | q.1 < t i} := by
      have h := hz.1
      rwa [hT'_base] at h
    have hzV : p z ∈ V := by
      have h := hz.2
      rwa [he'_base] at h
    have hzy : (p z).1 < t i := hzT'.2
    have hfix : r (p z) = p z := by
      rcases h : p z with ⟨x, y⟩
      have hx' : x < t i := by simpa [h] using hzy
      simp [r, min_eq_left (le_of_lt hx')]
    have hT'z : T' z = T z := congrFun (T.coe_restrOpen {q : I × I | q.1 < t i}
      (isOpen_lt continuous_fst continuous_const)) z
    rw [hT'z]
    exact (Ti.gauge_eq_of_retraction T V hVopen hV r hr hrV hzV hfix).symm
  let Tnew := glueOfEqOn T' e' hEq
  have hTnew_base : Tnew.baseSet = T'.baseSet ∪ e'.baseSet := glueOfEqOn_baseSet T' e' hEq
  have hTnew_compat : CompatibleWithAtlas G A Tnew := by
    intro e'' he''
    exact IsCompatible.glueOfEqOn hEq (hT'_compat e'' he'') (he' e'' he'')
  refine ⟨Tnew, hTnew_compat, ?_, ?_⟩
  · intro z hz hy
    have hzU : p z ∈ T'.baseSet ∪ e'.baseSet := by rwa [hTnew_base] at hz
    rw [Set.mem_union] at hzU
    rcases hzU with hzT' | hze'
    · rw [glueOfEqOn_apply_left T' e' hEq hzT']
      have hzT : p z ∈ T.baseSet := by
        have h := hzT'
        rw [hT'_base] at h
        exact h.1
      exact hT_bottom z hzT hy
    · rw [glueOfEqOn_apply_right T' e' hEq hze']
      have hze'V : p z ∈ V := by rwa [he'_base] at hze'
      by_cases hlt : (p z).1 < t i
      · have hfix : r (p z) = p z := by
          rcases h : p z with ⟨x, y⟩
          have hx' : x < t i := by simpa [h] using hlt
          simp [r, min_eq_left (le_of_lt hx')]
        have he'z : Ti.gauge T V hVopen hV r hr hrV z = T z :=
          Ti.gauge_eq_of_retraction T V hVopen hV r hr hrV hze'V hfix
        rw [he'z]
        have hzT : p z ∈ T.baseSet := by
          refine hT_cover ⟨?_, mem_univ _⟩
          change ((p z).1 : ℝ) < (t i : ℝ) + ε
          have hltR : ((p z).1 : ℝ) < (t i : ℝ) := hlt
          linarith [hltR, hε]
        exact hT_bottom z hzT hy
      · -- The cut point is on the bottom edge: both trivializations agree with `e₀` there.
        have hTi_mem : (t i, (0 : I)) ∈ Ti.baseSet := by
          rw [hTi_base]
          exact ⟨hcut_mem, mem_univ _⟩
        have hT_mem : (t i, (0 : I)) ∈ T.baseSet :=
          hT_cover ⟨by change (t i : ℝ) < (t i : ℝ) + ε; linarith [hε], mem_univ _⟩
        have hEqFib : EqOn Ti T (p ⁻¹' {(t i, (0 : I))}) := by
          intro w hw
          have hw0 : (p w).2 = 0 := by rw [hw]
          have hwTi : p w ∈ Ti.baseSet := by rw [hw]; exact hTi_mem
          have hwT : p w ∈ T.baseSet := by rw [hw]; exact hT_mem
          rw [hTi_bottom w hwTi hw0, hT_bottom w hwT hw0]
        have hc := coordChange_eq_id_of_eqOn_fibre (e₁ := Ti) (e₂ := T)
          (b := (t i, (0 : I))) hTi_mem hEqFib
        have hrz : r (p z) = (t i, (0 : I)) := by
          rcases h : p z with ⟨x, y⟩
          have hy' : y = (0 : I) := by simpa [h] using hy
          have hlt' : ¬ x < t i := by simpa [h] using hlt
          have hx' : t i ≤ x := le_of_not_gt hlt'
          simp [r, hy', min_eq_right hx']
        rw [show Ti.gauge T V hVopen hV r hr hrV z =
            (p z, Ti.coordChange T (r (p z)) (Ti z).2) from
          Ti.gauge_apply T V hVopen hV r hr hrV z]
        rw [hrz, hc]
        have hTi_mem_z : p z ∈ Ti.baseSet := by
          rw [hTi_base]
          exact ⟨hze'V.1, mem_univ _⟩
        have hTi_z : (p z, (Ti z).2) = Ti z := Ti.mk_proj_snd' hTi_mem_z
        change (p z, (Ti z).2) = e₀ z
        rw [hTi_z]
        exact hTi_bottom z hTi_mem_z hy
  · intro q hq
    rw [hTnew_base, Set.mem_union]
    by_cases hlt : (q.1 : ℝ) < (t i : ℝ)
    · left
      rw [hT'_base]
      refine ⟨hT_cover ⟨?_, mem_univ _⟩, hlt⟩
      change (q.1 : ℝ) < (t i : ℝ) + ε
      linarith [hlt, hε]
    · right
      rw [he'_base]
      refine ⟨?_, mem_univ _⟩
      refine Ucol_contains_Ico_add (hmono := hmono) (hε := hε) (hcell := hcell) a ⟨?_, ?_⟩
      · simpa only [a] using le_of_not_gt hlt
      · simpa [a] using hq.1

/-- **Column sweep.** The column trivializations glue to a trivialization over the whole square
which agrees with `e₀` over the bottom edge. -/
theorem exists_square (hn : 0 < n) (ht0 : t 0 = 0) (htn : t n = 1) :
    ∃ T : Trivialization F p,
      CompatibleWithAtlas G A T ∧
      (∀ z, p z ∈ T.baseSet → (p z).2 = 0 → T z = e₀ z) ∧
      T.baseSet = univ := by
  have hcol : ∀ a : Fin n, ∃ T : Trivialization F p,
      CompatibleWithAtlas G A T ∧
      (∀ z, p z ∈ T.baseSet → (p z).2 = 0 → T z = e₀ z) ∧
      T.baseSet = Ucol n ε xCell a ×ˢ univ :=
    fun a => exists_column (hmono := hmono) (hε := hε) (hcell := hcell)
      (hbaseCell := hbaseCell) (heCell := heCell) (hA := hA) (h₀ := h₀) (he₀ := he₀)
      a hn ht0 htn
  choose Tcol hTcol using hcol
  have hstep : ∀ m, 1 ≤ m → m ≤ n →
      ∃ T : Trivialization F p,
        CompatibleWithAtlas G A T ∧
        (∀ z, p z ∈ T.baseSet → (p z).2 = 0 → T z = e₀ z) ∧
        {x : I | (x : ℝ) < (t m : ℝ) + ε} ×ˢ (univ : Set I) ⊆ T.baseSet := by
    intro m hm
    refine Nat.le_induction ?base ?step m hm
    · intro _
      let a0 : Fin n := ⟨0, hn⟩
      obtain ⟨hcomp, hbot, hbase⟩ := hTcol a0
      refine ⟨Tcol a0, hcomp, hbot, ?_⟩
      intro q hq
      rw [hbase]
      refine ⟨?_, mem_univ _⟩
      refine Ucol_contains_Ico_add (hmono := hmono) (hε := hε) (hcell := hcell) a0 ⟨?_, ?_⟩
      · simpa [a0, ht0] using q.1.property.1
      · simpa [a0] using hq.1
    · intro k _hk ih hkn
      obtain ⟨T, hcomp, hbot, hcov⟩ := ih (Nat.le_of_succ_le hkn)
      have hklt : k < n := Nat.lt_of_succ_le hkn
      obtain ⟨hTi_comp, hTi_bot, hTi_base⟩ := hTcol ⟨k, hklt⟩
      exact attach_column (hmono := hmono) (hε := hε) (hcell := hcell) (hA := hA)
        k hklt T hcomp hbot hcov (Tcol ⟨k, hklt⟩) hTi_comp hTi_bot hTi_base
  obtain ⟨T, hcomp, hbot, hcov⟩ := hstep n hn le_rfl
  have hcover : (univ : Set (I × I)) ⊆ T.baseSet := by
    intro q _
    refine hcov ⟨?_, mem_univ _⟩
    have hq1 : (q.1 : ℝ) ≤ 1 := q.1.property.2
    have h1 : (t n : ℝ) = 1 := by simpa using congrArg (fun x : I => (x : ℝ)) htn
    change (q.1 : ℝ) < (t n : ℝ) + ε
    linarith [hε, hq1]
  have hbase : T.baseSet = univ := eq_univ_of_univ_subset hcover
  refine ⟨T, hcomp, ?_, hbase⟩
  intro z hz hy
  exact hbot z hz hy

end RowCol

end TauCeti

namespace TauCeti

/-! ### The main theorem and its corollaries -/

/-- **`G`-bundles over the square are trivial with a prescribed identification over the bottom
edge.** Let `G` be a subgroup of the self-homeomorphisms of a topological space `F`, let
`p : Z → [0, 1] × [0, 1]` carry a `G`-atlas `A`, and let `e₀` be a trivialization over the bottom
edge `[0, 1] × {0}` whose fibre identification is `G`-compatible with `A`. Then there is a
trivialization over the whole square which agrees with `e₀` over the bottom edge and is
`G`-compatible with every member of `A`. No hypothesis on `F` or on `G` is needed. -/
theorem IsStructureGroupAtlas.exists_trivialization_baseSet_eq_univ_square
    {F Z : Type*} [TopologicalSpace F] [TopologicalSpace Z]
    {G : Subgroup (F ≃ₜ F)} {p : Z → I × I} {A : Set (Trivialization F p)}
    (hA : IsStructureGroupAtlas G A) (e₀ : Trivialization F p)
    (h₀ : (univ : Set I) ×ˢ ({0} : Set I) ⊆ e₀.baseSet)
    (he₀ : ∀ e ∈ A, e₀.IsCompatible G e) :
    ∃ T : Trivialization F p,
      T.baseSet = univ ∧
      (∀ z, (p z).2 = 0 → T z = e₀ z) ∧
      ∀ e ∈ A, T.IsCompatible G e := by
  let U : A → Set (I × I) := fun e => e.val.baseSet
  have hU : ∀ x : I × I, ∃ j : A, U j ∈ 𝓝 x := by
    intro x
    obtain ⟨e, heA, hx⟩ := hA.exists_mem_baseSet x
    exact ⟨⟨e, heA⟩, e.open_baseSet.mem_nhds hx⟩
  obtain ⟨n, t, hn, ht0, hmono, htn, -, -, ε, hε, hgrid⟩ :=
    ContinuousMap.exists_grid_subdivision_ball (f := ContinuousMap.id (I × I)) (U := U) (hU := hU)
      (S := ∅) (hS := countable_empty) (h0 := by simp) (h1 := by simp)
      (T := ∅) (hT := by simp)
  let xCell : Fin n → Fin n → I × I := fun a b => Classical.choose (hgrid a b)
  let eCellA : Fin n → Fin n → A := fun a b =>
    Classical.choose (Classical.choose_spec (hgrid a b))
  have hspec : ∀ a b : Fin n,
      MapsTo (id : I × I → I × I)
        (Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1))) (Metric.ball (xCell a b) ε) ∧
      Metric.ball (xCell a b) (2 * ε) ⊆ (eCellA a b).val.baseSet :=
    fun a b => Classical.choose_spec (Classical.choose_spec (hgrid a b))
  let eCell : Fin n → Fin n → Trivialization F p := fun a b => (eCellA a b).val
  have heCell : ∀ a b : Fin n, eCell a b ∈ A := fun a b => (eCellA a b).property
  have hcell : ∀ a b : Fin n,
      Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1)) ⊆ Metric.ball (xCell a b) ε :=
    fun a b q hq => (hspec a b).1 hq
  have hbaseCell : ∀ a b : Fin n,
      Ucol n ε xCell a ×ˢ Urow n ε xCell a b ⊆ (eCell a b).baseSet := by
    intro a b q hq
    have hx : dist q.1 (xCell a b).1 < 2 * ε := hq.1 b
    have hy : dist q.2 (xCell a b).2 < 2 * ε := hq.2
    have hball : q ∈ Metric.ball (xCell a b) (2 * ε) := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hx hy
    exact (hspec a b).2 hball
  have he₀' : CompatibleWithAtlas G A e₀ := he₀
  obtain ⟨T, hcomp, hbot, hbase⟩ :=
    exists_square (hmono := hmono) (hε := hε) (hcell := hcell) (hbaseCell := hbaseCell)
      (heCell := heCell) (hA := hA) (h₀ := h₀) (he₀ := he₀') hn ht0 htn
  refine ⟨T, hbase, ?_, ?_⟩
  · intro z hz
    exact hbot z (by rw [hbase]; exact mem_univ (p z)) hz
  · intro e he
    exact hcomp e he

/-- **A locally trivial map over the square with arbitrary fibre is a product**, with a
prescribed identification of the fibre over the bottom edge. -/
theorem exists_homeomorph_prod_square_of_exists_trivialization
    {F Z : Type*} [TopologicalSpace F] [TopologicalSpace Z] {p : Z → I × I}
    (h : ∀ x : I × I, ∃ e : Trivialization F p, x ∈ e.baseSet)
    (e₀ : Trivialization F p) (h₀ : (univ : Set I) ×ˢ ({0} : Set I) ⊆ e₀.baseSet) :
    ∃ φ : Z ≃ₜ (I × I) × F, (∀ z, (φ z).1 = p z) ∧
      ∀ z, (p z).2 = 0 → φ z = (p z, (e₀ z).2) := by
  have hA : IsStructureGroupAtlas (⊤ : Subgroup (F ≃ₜ F)) (univ : Set (Trivialization F p)) :=
    IsStructureGroupAtlas.top (A := univ) (by simpa using h)
  obtain ⟨T, hbase, hbot, -⟩ :=
    IsStructureGroupAtlas.exists_trivialization_baseSet_eq_univ_square
      (hA := hA) e₀ h₀ (fun e _ => isCompatible_top e₀ e)
  refine ⟨T.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
    (by simp [T.source_eq, hbase]) (by simp [T.target_eq, hbase]), fun z => ?_, fun z hz => ?_⟩
  · rw [OpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv_apply,
      Trivialization.coe_coe, T.coe_fst' (hbase ▸ mem_univ (p z))]
  · rw [OpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv_apply,
      Trivialization.coe_coe]
    have hz' : T z = e₀ z := hbot z hz
    rw [hz']
    exact (e₀.mk_proj_snd' (h₀ ⟨mem_univ _, by simpa using hz⟩)).symm

end TauCeti
