/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Order
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.MvPolynomial.Rename
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.UniformSpace.Pi
public import TauCeti.RingTheory.TowerLimit

/-!
# The coordinate algebra of tuples of Laurent series

Fix a commutative ring `k` and an index type `ι`. A tuple `q = (q_i)_(i : ι)` of Laurent series
over a commutative `k`-algebra `R` with poles of order at most `N` has the coordinates
`q_(i,j) = coeff_j(q_i)`, `j ≥ -N`. The ind-affine space of such tuples is the union of the affine
spaces `(t^(-N) R[[t]])^ι`, whose coordinate algebras are the polynomial algebras

`A_N = k[q_(i,j) : i : ι, j ≥ -N]`

(`TauCeti.LaurentCoordinateAlgebra.Stage`). The closed inclusion of the stage `N` into the stage
`M ≥ N` corresponds to the restriction `A_M → A_N` which sends the coordinates with
`-M ≤ j < -N` to zero and keeps the others (`TauCeti.LaurentCoordinateAlgebra.stageRestrict`).
The coordinate algebra of the ind-affine space is the inverse limit

`lim_N A_N`

of these restrictions (`TauCeti.LaurentCoordinateAlgebra`), the algebra of compatible sequences
of polynomials, with the projections `proj N` to the stages. It is the limit of a tower of rings
in the sense of `TauCeti.IsRingTowerLimit`, every projection is surjective, and its topology is
the inverse-limit topology for discrete stages: the kernels of the projections form a basis of
neighbourhoods of zero, and it is a complete Hausdorff topological ring.

Each coordinate `q_(i,j)`, for every integer `j`, is an element of the limit
(`TauCeti.LaurentCoordinateAlgebra.coord`), whose image in the stage `N` is the variable
`q_(i,j)` when `j ≥ -N` and zero otherwise. A compatible sequence may involve infinitely many
coordinates: the sequence whose image in the stage `N` is `∑_(-N ≤ j < 0) q_(i,j)` is compatible,
and it is not a polynomial in finitely many coordinates.

**Evaluation.** A tuple `q` of Laurent series over `R` whose poles are bounded by `N`
(`TauCeti.LaurentCoordinateAlgebra.IsPoleBound`) defines the character
`eval_q : lim_N A_N → R` obtained by projecting to the stage `N` and substituting
`q_(i,j) ↦ coeff_j(q_i)` (`TauCeti.LaurentCoordinateAlgebra.eval`). It is independent of the
admissible `N` (`TauCeti.LaurentCoordinateAlgebra.eval_eq_comp`), takes the value `coeff_j(q_i)` at
every coordinate `q_(i,j)` (`TauCeti.LaurentCoordinateAlgebra.eval_coord`), kills the kernel of the
projection to every admissible stage, and is natural in `R`
(`TauCeti.LaurentCoordinateAlgebra.eval_map`). A finite tuple always has a common pole bound
(`TauCeti.LaurentCoordinateAlgebra.exists_isPoleBound`).

**Continuous characters.** For a discrete `k`-algebra `R`, a character of the coordinate algebra
is continuous exactly when it kills the kernel of some projection
(`TauCeti.LaurentCoordinateAlgebra.continuous_iff_exists_proj_eq_zero`). For finite `ι` the
evaluations are then exactly the continuous characters: `q ↦ eval_q` is a bijection from the
`ι`-tuples of Laurent series over `R` onto the continuous `k`-algebra maps to `R`
(`TauCeti.LaurentCoordinateAlgebra.continuousCharacterEquiv`). This is the sense in which the
topological algebra `lim_N A_N` represents the ind-affine space of Laurent tuples on discrete test
algebras.

For opers on the punctured disc in Drinfeld–Sokolov coordinates, with `ι` indexing the
coordinates, this is the topological algebra of functions on opers, and evaluation at an oper is
the character of this algebra attached to that oper.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.Stage`: the polynomial algebra `A_N`.
* `TauCeti.LaurentCoordinateAlgebra.stageRestrict`: the restriction `A_M → A_N`.
* `TauCeti.LaurentCoordinateAlgebra`: the inverse limit `lim_N A_N`, with its projections
  `TauCeti.LaurentCoordinateAlgebra.proj`, coordinates `TauCeti.LaurentCoordinateAlgebra.coord`
  and its inverse-limit uniform structure.
* `TauCeti.LaurentCoordinateAlgebra.stageLift`: the polynomial section `A_N → lim_N A_N` of the
  projection.
* `TauCeti.LaurentCoordinateAlgebra.eval`: evaluation at a tuple of Laurent series with bounded
  poles.
* `TauCeti.LaurentCoordinateAlgebra.continuousCharacterEquiv`: tuples of Laurent series are the
  continuous characters.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.isRingTowerLimit_proj`: the coordinate algebra is the limit of
  the tower of stages.
* `TauCeti.LaurentCoordinateAlgebra.proj_surjective`: the projections are surjective.
* `TauCeti.LaurentCoordinateAlgebra.hasBasis_nhds_zero`: the kernels of the projections form a
  basis of neighbourhoods of zero.
* `TauCeti.LaurentCoordinateAlgebra.eval_eq_comp`, `TauCeti.LaurentCoordinateAlgebra.eval_coord`,
  `TauCeti.LaurentCoordinateAlgebra.eval_map`: evaluation is independent of the admissible stage,
  is the coefficient on coordinates and is natural in the coefficients.
* `TauCeti.LaurentCoordinateAlgebra.continuous_iff_exists_proj_eq_zero`: a character with discrete
  values is continuous exactly when it kills the kernel of some projection.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §4.3.1, (4.3-1), for the polynomial
  algebra of functions on regular opers in Drinfeld–Sokolov coordinates, and Lemma 4.3.5 for the
  completion of the polynomial algebra in all coefficients in which the ideals generated by the
  coefficients of high pole order form a basis of neighbourhoods of `0`.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, Corollary 1.3.2, for the representation of the functor of opers on the punctured
  disc by the ind-scheme of Laurent series with values in the Kostant slice.
-/

public section

noncomputable section

open MvPolynomial Filter Topology

namespace TauCeti

namespace LaurentCoordinateAlgebra

variable (ι k : Type*) [CommRing k]

/-- The coordinates `q_(i,j)` with `j ≥ -N` of a tuple of Laurent series with poles of order at most
`N`, indexed by `ι`. -/
abbrev StageIndex (N : ℕ) : Type _ :=
  {p : ι × ℤ // -(N : ℤ) ≤ p.2}

/-- The coordinate algebra `A_N = k[q_(i,j) : j ≥ -N]` of the `ι`-tuples of Laurent series with
poles of order at most `N`. -/
abbrev Stage (N : ℕ) : Type _ :=
  MvPolynomial (StageIndex ι N) k

variable {ι k}

variable (ι) in
/-- For `N ≤ M`, the coordinates allowed at the stage `N` are among those allowed at the stage
`M`. -/
def stageInclusion {N M : ℕ} (h : N ≤ M) : StageIndex ι N ↪ StageIndex ι M :=
  Subtype.impEmbedding _ _ fun _ hp ↦ by omega

@[simp]
theorem coe_stageInclusion {N M : ℕ} (h : N ≤ M) (p : StageIndex ι N) :
    (stageInclusion ι h p : ι × ℤ) = p :=
  (rfl)

/-- The restriction `A_M → A_N` of coordinate algebras for `N ≤ M`, dual to the inclusion of the
tuples with poles of order at most `N` among those with poles of order at most `M`: it keeps the
coordinates `q_(i,j)` with `j ≥ -N` and sends the others to zero. It is
`MvPolynomial.killCompl` along `TauCeti.LaurentCoordinateAlgebra.stageInclusion`. -/
def stageRestrict {N M : ℕ} (h : N ≤ M) : Stage ι k M →ₐ[k] Stage ι k N :=
  killCompl (stageInclusion ι h).injective

theorem stageRestrict_X_of_le {N M : ℕ} (h : N ≤ M) (p : StageIndex ι M)
    (hp : -(N : ℤ) ≤ p.val.2) : stageRestrict (k := k) h (X p) = X ⟨p.val, hp⟩ :=
  killCompl_X (stageInclusion ι h).injective ⟨p.val, hp⟩

theorem stageRestrict_X_of_lt {N M : ℕ} (h : N ≤ M) (p : StageIndex ι M)
    (hp : p.val.2 < -(N : ℤ)) : stageRestrict (k := k) h (X p) = 0 :=
  killCompl_X_of_notMem_range _ fun ⟨p', hp'⟩ ↦ by
    have := p'.property
    rw [← hp', coe_stageInclusion] at hp
    omega

@[simp]
theorem stageRestrict_X {N M : ℕ} (h : N ≤ M) (p : StageIndex ι M) :
    stageRestrict (k := k) h (X p) = if hp : -(N : ℤ) ≤ p.val.2 then X ⟨p.val, hp⟩ else 0 := by
  split_ifs with hp
  · exact stageRestrict_X_of_le h p hp
  · exact stageRestrict_X_of_lt h p (not_le.1 hp)

/-- Restricting a stage to itself is the identity. -/
@[simp]
theorem stageRestrict_refl (N : ℕ) :
    stageRestrict (ι := ι) (k := k) (le_refl N) = AlgHom.id k _ :=
  algHom_ext fun p ↦ by simp [stageRestrict_X_of_le _ p p.property]

/-- Restricting from `M` to `L` and then to `N ≤ L` is restricting from `M` to `N`. -/
theorem stageRestrict_comp_stageRestrict {N L M : ℕ} (hNL : N ≤ L) (hLM : L ≤ M) :
    (stageRestrict (ι := ι) (k := k) hNL).comp (stageRestrict hLM) =
      stageRestrict (hNL.trans hLM) := by
  refine algHom_ext fun p ↦ ?_
  by_cases hN : -(N : ℤ) ≤ p.val.2
  · have hL : -(L : ℤ) ≤ p.val.2 := by omega
    rw [AlgHom.comp_apply, stageRestrict_X_of_le _ _ hL, stageRestrict_X_of_le _ _ hN,
      stageRestrict_X_of_le hNL (⟨p.val, hL⟩ : StageIndex ι L) hN]
  · rw [AlgHom.comp_apply, stageRestrict_X_of_lt _ _ (not_le.1 hN)]
    by_cases hL : -(L : ℤ) ≤ p.val.2
    · rw [stageRestrict_X_of_le _ _ hL,
        stageRestrict_X_of_lt hNL (⟨p.val, hL⟩ : StageIndex ι L) (not_le.1 hN)]
    · rw [stageRestrict_X_of_lt _ _ (not_le.1 hL), map_zero]

@[simp]
theorem stageRestrict_stageRestrict {N L M : ℕ} (hNL : N ≤ L) (hLM : L ≤ M) (x : Stage ι k M) :
    stageRestrict hNL (stageRestrict hLM x) = stageRestrict (hNL.trans hLM) x :=
  AlgHom.congr_fun (stageRestrict_comp_stageRestrict hNL hLM) x

/-- For `N ≤ M` the restriction `A_M → A_N` is surjective. -/
theorem stageRestrict_surjective {N M : ℕ} (h : N ≤ M) :
    Function.Surjective (stageRestrict (ι := ι) (k := k) h) :=
  fun x ↦ ⟨rename (stageInclusion ι h) x, killCompl_rename_app _ x⟩

variable (ι k) in
/-- The compatible sequences of polynomials `x_N ∈ A_N`, those with `x_N` the restriction of
`x_(N+1)` for every `N`, as a subalgebra of `∀ N, A_N`. -/
def compatibleSubalgebra : Subalgebra k (∀ N : ℕ, Stage ι k N) where
  carrier := {x | ∀ N, stageRestrict N.le_succ (x (N + 1)) = x N}
  mul_mem' hx hy N := by simp [hx N, hy N]
  add_mem' hx hy N := by simp [hx N, hy N]
  algebraMap_mem' r N := by simp

theorem mem_compatibleSubalgebra {x : ∀ N : ℕ, Stage ι k N} :
    x ∈ compatibleSubalgebra ι k ↔ ∀ N, stageRestrict N.le_succ (x (N + 1)) = x N :=
  Iff.rfl

end LaurentCoordinateAlgebra

variable (ι k : Type*) [CommRing k]

/-- The coordinate algebra `lim_N A_N` of the ind-affine space of `ι`-tuples of Laurent series over
`k`: the inverse limit of the polynomial algebras `A_N = k[q_(i,j) : j ≥ -N]` along the
restrictions `A_(N+1) → A_N` killing the coordinates `q_(i,-N-1)`. It carries the inverse-limit
topology of the discrete stages. -/
abbrev LaurentCoordinateAlgebra : Type _ :=
  LaurentCoordinateAlgebra.compatibleSubalgebra ι k

namespace LaurentCoordinateAlgebra

variable {ι k}

/-- The projection `lim_N A_N → A_N` to the stage `N`. -/
def proj (N : ℕ) : LaurentCoordinateAlgebra ι k →ₐ[k] Stage ι k N :=
  (Pi.evalAlgHom k (fun N ↦ Stage ι k N) N).comp (compatibleSubalgebra ι k).val

theorem proj_apply (N : ℕ) (x : LaurentCoordinateAlgebra ι k) :
    proj N x = (x : ∀ N, Stage ι k N) N :=
  (rfl)

/-- An element of the coordinate algebra is determined by its projections. -/
@[ext]
theorem ext {x y : LaurentCoordinateAlgebra ι k} (h : ∀ N, proj N x = proj N y) : x = y :=
  Subtype.ext (funext h)

/-- The projections are compatible with the restrictions between stages. -/
@[simp]
theorem stageRestrict_proj {N M : ℕ} (h : N ≤ M) (x : LaurentCoordinateAlgebra ι k) :
    stageRestrict h (proj M x) = proj N x := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    rw [← stageRestrict_stageRestrict hNM M.le_succ, proj_apply, proj_apply,
      mem_compatibleSubalgebra.1 x.property M, ← proj_apply, ih, proj_apply]

variable (ι k) in
/-- The coordinate algebra, with its projections, is the limit of the tower of stages along the
restrictions. -/
theorem isRingTowerLimit_proj :
    IsRingTowerLimit (fun N ↦ (stageRestrict (ι := ι) (k := k) N.le_succ).toRingHom)
      fun N ↦ (proj N).toRingHom where
  comp_eq N := RingHom.ext fun x ↦ stageRestrict_proj N.le_succ x
  existsUnique x hx := ⟨⟨x, mem_compatibleSubalgebra.2 hx⟩, fun _ ↦ rfl,
    fun _ hy ↦ ext fun N ↦ hy N⟩

/-- An element killed by the projection to the stage `M` is killed by the projection to every stage
`N ≤ M`. -/
theorem proj_eq_zero_of_le {N M : ℕ} (h : N ≤ M) {x : LaurentCoordinateAlgebra ι k}
    (hx : proj M x = 0) : proj N x = 0 := by
  rw [← stageRestrict_proj h, hx, map_zero]

/-- The coordinate `q_(i,j)`, for any integer `j`: its image in the stage `N` is the variable
`q_(i,j)` when `j ≥ -N`, and zero otherwise. -/
def coord (i : ι) (j : ℤ) : LaurentCoordinateAlgebra ι k :=
  ⟨fun N ↦ if h : -(N : ℤ) ≤ j then X ⟨(i, j), h⟩ else 0, mem_compatibleSubalgebra.2 fun N ↦ by
    by_cases hN : -(N : ℤ) ≤ j
    · rw [dite_eq_left (by omega : -((N + 1 : ℕ) : ℤ) ≤ j), dite_eq_left hN]
      exact stageRestrict_X_of_le _ (⟨(i, j), _⟩ : StageIndex ι (N + 1)) hN
    · rw [dite_eq_right hN]
      split_ifs
      · exact stageRestrict_X_of_lt _ _ (not_le.1 hN)
      · exact map_zero _⟩

@[simp]
theorem proj_coord {N : ℕ} (i : ι) (j : ℤ) :
    proj N (coord (k := k) i j) = if h : -(N : ℤ) ≤ j then X ⟨(i, j), h⟩ else 0 :=
  (rfl)

theorem proj_coord_of_le {N : ℕ} (i : ι) {j : ℤ} (h : -(N : ℤ) ≤ j) :
    proj N (coord (k := k) i j) = X ⟨(i, j), h⟩ := by
  simp [h]

theorem proj_coord_of_lt {N : ℕ} (i : ι) {j : ℤ} (h : j < -(N : ℤ)) :
    proj N (coord (k := k) i j) = 0 := by
  simp [not_le.2 h]

/-- The polynomial section `A_N → lim_N A_N` of the projection to the stage `N`, sending the
variable `q_(i,j)` to the coordinate `q_(i,j)`. -/
def stageLift (N : ℕ) : Stage ι k N →ₐ[k] LaurentCoordinateAlgebra ι k :=
  aeval fun p ↦ coord p.val.1 p.val.2

@[simp]
theorem stageLift_X {N : ℕ} (p : StageIndex ι N) :
    stageLift (k := k) N (X p) = coord p.val.1 p.val.2 :=
  aeval_X _ _

/-- The polynomial section is a section of the projection. -/
@[simp]
theorem proj_stageLift (N : ℕ) (x : Stage ι k N) : proj N (stageLift N x) = x := by
  have : (proj N).comp (stageLift (ι := ι) (k := k) N) = AlgHom.id k _ :=
    algHom_ext fun p ↦ by simp [proj_coord_of_le _ p.property]
  exact AlgHom.congr_fun this x

theorem proj_surjective (N : ℕ) : Function.Surjective (proj (ι := ι) (k := k) N) :=
  fun x ↦ ⟨stageLift N x, proj_stageLift N x⟩

/-- Two algebra maps out of the coordinate algebra which kill the kernel of the same projection
agree as soon as they agree on the coordinates. -/
theorem algHom_ext_of_proj_eq_zero {R : Type*} [CommRing R] [Algebra k R]
    {χ ψ : LaurentCoordinateAlgebra ι k →ₐ[k] R} {N : ℕ}
    (hχ : ∀ x, proj N x = 0 → χ x = 0) (hψ : ∀ x, proj N x = 0 → ψ x = 0)
    (h : ∀ i j, χ (coord i j) = ψ (coord i j)) : χ = ψ := by
  have hlift : χ.comp (stageLift N) = ψ.comp (stageLift N) :=
    algHom_ext fun p ↦ by simpa using h p.val.1 p.val.2
  ext x
  have hx : proj N (x - stageLift N (proj N x)) = 0 := by simp
  have hχx := hχ _ hx
  have hψx := hψ _ hx
  rw [map_sub, sub_eq_zero] at hχx hψx
  rw [hχx, hψx]
  exact AlgHom.congr_fun hlift _

/-! ### Evaluation at tuples of Laurent series -/

section PoleBound

variable {R : Type*} [Zero R]

/-- The natural number `N` bounds the poles of the tuple `q` of Laurent series: every coefficient
of order below `-N` vanishes. -/
def IsPoleBound (q : ι → LaurentSeries R) (N : ℕ) : Prop :=
  ∀ i, ∀ j < -(N : ℤ), (q i).coeff j = 0

theorem IsPoleBound.mono {q : ι → LaurentSeries R} {N M : ℕ} (hN : IsPoleBound q N)
    (h : N ≤ M) : IsPoleBound q M :=
  fun i j hj ↦ hN i j (by omega)

/-- A finite tuple of Laurent series has a common pole bound. -/
theorem exists_isPoleBound [Finite ι] (q : ι → LaurentSeries R) : ∃ N, IsPoleBound q N := by
  obtain ⟨N, hN⟩ := Finite.exists_le fun i ↦ (-(q i).order).toNat
  exact ⟨N, fun i j hj ↦ HahnSeries.coeff_eq_zero_of_lt_order (by have := hN i; omega)⟩

/-- Applying a zero-preserving map to the coefficients preserves pole bounds. -/
theorem IsPoleBound.map {S F : Type*} [Zero S] [FunLike F R S] [ZeroHomClass F R S]
    {q : ι → LaurentSeries R} {N : ℕ} (hN : IsPoleBound q N) (f : F) :
    IsPoleBound (fun i ↦ (q i).map f) N :=
  fun i j hj ↦ by simp [hN i j hj]

end PoleBound

section Eval

variable {R : Type*} [CommRing R] [Algebra k R]

/-- The evaluation `A_N → R` at a tuple `q` of Laurent series, substituting `coeff_j(q_i)` for the
variable `q_(i,j)`. -/
def stageEval (q : ι → LaurentSeries R) (N : ℕ) : Stage ι k N →ₐ[k] R :=
  aeval fun p ↦ (q p.val.1).coeff p.val.2

@[simp]
theorem stageEval_X (q : ι → LaurentSeries R) {N : ℕ} (p : StageIndex ι N) :
    stageEval (k := k) q N (X p) = (q p.val.1).coeff p.val.2 :=
  aeval_X _ _

/-- If `N` bounds the poles of `q`, evaluating at `q` on the stage `M` factors through the
restriction to the stage `N`. -/
theorem stageEval_comp_stageRestrict {q : ι → LaurentSeries R} {N M : ℕ} (hN : IsPoleBound q N)
    (h : N ≤ M) : (stageEval (k := k) q N).comp (stageRestrict h) = stageEval q M := by
  refine algHom_ext fun p ↦ ?_
  by_cases hp : -(N : ℤ) ≤ p.val.2
  · simp [stageRestrict_X_of_le _ _ hp]
  · simp [stageRestrict_X_of_lt _ _ (not_le.1 hp), hN p.val.1 p.val.2 (not_le.1 hp)]

/-- If `N` and `M` both bound the poles of `q`, evaluating at `q` after the projection to the stage
`N` or to the stage `M` gives the same character. -/
theorem stageEval_comp_proj_eq {q : ι → LaurentSeries R} {N M : ℕ} (hN : IsPoleBound q N)
    (hM : IsPoleBound q M) :
    (stageEval (k := k) q N).comp (proj N) = (stageEval q M).comp (proj M) := by
  wlog h : N ≤ M generalizing N M
  · exact (this hM hN (by omega)).symm
  ext x
  simp [← stageEval_comp_stageRestrict hN h]

/-- The evaluation `eval_q : lim_N A_N → R` at a tuple `q` of Laurent series with bounded poles:
the projection to any stage `N` bounding the poles, followed by the substitution
`q_(i,j) ↦ coeff_j(q_i)`. -/
def eval (q : ι → LaurentSeries R) (hq : ∃ N, IsPoleBound q N) :
    LaurentCoordinateAlgebra ι k →ₐ[k] R :=
  (stageEval q hq.choose).comp (proj hq.choose)

/-- Evaluation at `q` may be computed in any stage bounding the poles of `q`. -/
theorem eval_eq_comp {q : ι → LaurentSeries R} (hq : ∃ N, IsPoleBound q N) {N : ℕ}
    (hN : IsPoleBound q N) : eval (k := k) q hq = (stageEval q N).comp (proj N) :=
  stageEval_comp_proj_eq hq.choose_spec hN

/-- Evaluation at `q` sends the coordinate `q_(i,j)` to the coefficient `coeff_j(q_i)`, for every
integer `j`. -/
@[simp]
theorem eval_coord {q : ι → LaurentSeries R} (hq : ∃ N, IsPoleBound q N) (i : ι) (j : ℤ) :
    eval (k := k) q hq (coord i j) = (q i).coeff j := by
  obtain ⟨N, hN⟩ := hq
  rw [eval_eq_comp _ hN, AlgHom.comp_apply]
  by_cases h : -(N : ℤ) ≤ j
  · simp [proj_coord_of_le i h]
  · simp [proj_coord_of_lt i (not_le.1 h), hN i j (not_le.1 h)]

/-- Evaluation at `q` kills the kernel of the projection to every stage bounding the poles of
`q`. -/
theorem eval_eq_zero_of_proj_eq_zero {q : ι → LaurentSeries R} (hq : ∃ N, IsPoleBound q N) {N : ℕ}
    (hN : IsPoleBound q N) {x : LaurentCoordinateAlgebra ι k} (hx : proj N x = 0) :
    eval (k := k) q hq x = 0 := by
  rw [eval_eq_comp hq hN, AlgHom.comp_apply, hx, map_zero]

/-- Evaluation is natural in the coefficient algebra: evaluating at the image of `q` under a
coefficientwise algebra map `f` is evaluating at `q` and then applying `f`. -/
theorem eval_map {S : Type*} [CommRing S] [Algebra k S] {q : ι → LaurentSeries R}
    (hq : ∃ N, IsPoleBound q N) (f : R →ₐ[k] S) :
    eval (k := k) (fun i ↦ (q i).map f) (hq.imp fun _ hN ↦ hN.map f) = f.comp (eval q hq) := by
  obtain ⟨N, hN⟩ := hq
  refine algHom_ext_of_proj_eq_zero (N := N) (fun _ ↦ eval_eq_zero_of_proj_eq_zero _ (hN.map f))
    (fun x hx ↦ ?_) fun i j ↦ by simp
  rw [AlgHom.comp_apply, eval_eq_zero_of_proj_eq_zero _ hN hx, map_zero]

end Eval

/-! ### The inverse-limit topology -/

section Topology

/-- The discrete uniform structure on a stage, used to give the coordinate algebra the inverse-limit
uniform structure. -/
local instance stageUniformSpace (N : ℕ) : UniformSpace (Stage ι k N) := ⊥

/-- The inverse-limit uniform structure on the coordinate algebra, induced from the product of the
discrete stages. -/
instance : UniformSpace (LaurentCoordinateAlgebra ι k) :=
  instUniformSpaceSubtype

instance : IsTopologicalRing (LaurentCoordinateAlgebra ι k) :=
  inferInstanceAs (IsTopologicalRing (compatibleSubalgebra ι k).toSubring)

instance : T2Space (LaurentCoordinateAlgebra ι k) :=
  inferInstanceAs (T2Space (compatibleSubalgebra ι k))

private theorem isClosed_compatibleSubalgebra :
    IsClosed ((compatibleSubalgebra ι k : Set (∀ N : ℕ, Stage ι k N))) := by
  have : (compatibleSubalgebra ι k : Set (∀ N : ℕ, Stage ι k N)) =
      ⋂ N : ℕ, {x | stageRestrict N.le_succ (x (N + 1)) = x N} := by
    ext x
    simp [mem_compatibleSubalgebra]
  rw [this]
  exact isClosed_iInter fun N ↦ isClosed_eq
    ((continuous_of_discreteTopology).comp (continuous_apply _)) (continuous_apply _)

instance : CompleteSpace (LaurentCoordinateAlgebra ι k) :=
  have := isClosed_compatibleSubalgebra (ι := ι) (k := k)
  inferInstanceAs (CompleteSpace (compatibleSubalgebra ι k : Set (∀ N : ℕ, Stage ι k N)))

/-- The kernels of the projections form a basis of neighbourhoods of zero in the coordinate
algebra. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : LaurentCoordinateAlgebra ι k)).HasBasis (fun _ ↦ True)
      fun N ↦ {x | proj N x = 0} := by
  have h : 𝓝 (0 : LaurentCoordinateAlgebra ι k) = ⨅ N, 𝓟 {x | proj N x = 0} := by
    rw [nhds_subtype, nhds_pi, Filter.pi, Filter.comap_iInf]
    refine iInf_congr fun N ↦ ?_
    rw [Filter.comap_comap, nhds_discrete, ← Filter.principal_singleton, Filter.comap_principal]
    rfl
  rw [h]
  exact Filter.hasBasis_iInf_principal
    (Antitone.directed_ge fun _ _ hNM _ hx ↦ proj_eq_zero_of_le hNM hx)

end Topology

/-- A character of the coordinate algebra with values in a discrete algebra is continuous exactly
when it kills the kernel of the projection to some stage. -/
theorem continuous_iff_exists_proj_eq_zero {R : Type*} [CommRing R] [Algebra k R]
    [TopologicalSpace R] [DiscreteTopology R] (χ : LaurentCoordinateAlgebra ι k →ₐ[k] R) :
    Continuous χ ↔ ∃ N, ∀ x, proj N x = 0 → χ x = 0 := by
  refine ⟨fun hχ ↦ ?_, fun ⟨N, hN⟩ ↦ continuous_of_continuousAt_zero χ ?_⟩
  · have : (χ : LaurentCoordinateAlgebra ι k → R) ⁻¹' {0} ∈ 𝓝 0 :=
      hχ.continuousAt.preimage_mem_nhds (by simp)
    obtain ⟨N, -, hN⟩ := hasBasis_nhds_zero.mem_iff.1 this
    exact ⟨N, fun x hx ↦ hN hx⟩
  · rw [ContinuousAt, map_zero, nhds_discrete R, tendsto_pure]
    exact hasBasis_nhds_zero.eventually_iff.2 ⟨N, trivial, fun x hx ↦ hN x hx⟩

/-- Evaluation at a tuple of Laurent series with bounded poles is continuous, for a discrete
coefficient algebra. -/
theorem continuous_eval {R : Type*} [CommRing R] [Algebra k R] [TopologicalSpace R]
    [DiscreteTopology R] {q : ι → LaurentSeries R} (hq : ∃ N, IsPoleBound q N) :
    Continuous (eval (k := k) q hq) :=
  (continuous_iff_exists_proj_eq_zero _).2 (hq.imp fun _ hN _ ↦ eval_eq_zero_of_proj_eq_zero hq hN)

/-- **Tuples of Laurent series are the continuous characters.** For a finite index type and a
discrete `k`-algebra `R`, evaluation is a bijection from the `ι`-tuples of Laurent series over `R`
onto the continuous `k`-algebra maps from the coordinate algebra to `R`. The inverse sends a
character `χ` to the tuple with coefficients `coeff_j(q_i) = χ(q_(i,j))`. -/
def continuousCharacterEquiv [Finite ι] (R : Type*) [CommRing R] [Algebra k R]
    [TopologicalSpace R] [DiscreteTopology R] :
    (ι → LaurentSeries R) ≃ {χ : LaurentCoordinateAlgebra ι k →ₐ[k] R // Continuous χ} where
  toFun q := ⟨eval q (exists_isPoleBound q), continuous_eval _⟩
  invFun χ i := HahnSeries.ofSuppBddBelow (fun j ↦ χ.val (coord i j)) <| by
    obtain ⟨N, hN⟩ := (continuous_iff_exists_proj_eq_zero χ.val).1 χ.property
    refine ⟨-(N : ℤ), fun j hj ↦ not_lt.1 fun h ↦ hj ?_⟩
    exact hN _ (proj_coord_of_lt i h)
  left_inv q := funext fun i ↦ HahnSeries.ext (funext fun j ↦ eval_coord _ i j)
  right_inv χ := by
    obtain ⟨N, hN⟩ := (continuous_iff_exists_proj_eq_zero χ.val).1 χ.property
    exact Subtype.ext (algHom_ext_of_proj_eq_zero (N := N)
      (fun _ ↦ eval_eq_zero_of_proj_eq_zero _ fun i j hj ↦ hN _ (proj_coord_of_lt i hj)) hN
      fun i j ↦ eval_coord _ i j)

@[simp]
theorem continuousCharacterEquiv_apply_coe [Finite ι] {R : Type*} [CommRing R] [Algebra k R]
    [TopologicalSpace R] [DiscreteTopology R] (q : ι → LaurentSeries R) :
    (continuousCharacterEquiv (k := k) R q : LaurentCoordinateAlgebra ι k →ₐ[k] R) =
      eval q (exists_isPoleBound q) :=
  (rfl)

@[simp]
theorem coeff_continuousCharacterEquiv_symm_apply [Finite ι] {R : Type*} [CommRing R]
    [Algebra k R] [TopologicalSpace R] [DiscreteTopology R]
    (χ : {χ : LaurentCoordinateAlgebra ι k →ₐ[k] R // Continuous χ}) (i : ι) (j : ℤ) :
    ((continuousCharacterEquiv R).symm χ i).coeff j = χ.val (coord i j) :=
  (rfl)

end LaurentCoordinateAlgebra

end TauCeti
