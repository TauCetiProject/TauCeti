/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Radical

import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# Polarization data for quadratic spaces

This file packages the decomposition used to construct spinor modules: two isotropic subspaces
in a left- and right-nondegenerate polar pairing and an orthogonal remainder embedded in the
scalar line. It also records two elementary consequences: the polar form vanishes identically on
each isotropic summand, and a basis of the first summand has a Kronecker-dual family of vectors in
the second.

The decomposition also counts dimensions. Over any commutative ring the remainder embeds in the
scalar line, so is at most a line; over a field the two isotropic summands are moreover dual to each
other, so equidimensional when they are finite-dimensional. Then `dim V = 2 · dim W + dim line` with
`dim line ≤ 1`, and the parity of `dim V` decides which, giving `dim W = l` both in dimension `2l`
(type `Dₗ`) and in dimension `2l + 1` (type `Bₗ`).

## Main definitions

* `TauCeti.SpinPolarizationData` records the decomposition and its consumer-facing coordinates.
* `TauCeti.SpinPolarizationData.dualVector`: given a basis of the first isotropic summand, the
  vector of the second summand matching a coordinate functional of that basis.
* `TauCeti.SpinPolarizationData.dualBasis`: the resulting basis of the second isotropic summand.

## Main results

* `TauCeti.SpinPolarizationData.ext_of_lineCoordinate`: polarization data are determined by their
  three summands and the remainder coordinate.
* `TauCeti.SpinPolarizationData.polar_W_eq_zero` and
  `TauCeti.SpinPolarizationData.polar_W'_eq_zero`: the polar form vanishes on each isotropic
  summand.
* `TauCeti.SpinPolarizationData.isOrtho_W_line` and
  `TauCeti.SpinPolarizationData.isOrtho_line_W'`: the orthogonal remainder is orthogonal to each
  isotropic summand.
* `TauCeti.SpinPolarizationData.polar_dualVector`: the dual vectors pair with the chosen basis by
  the Kronecker delta.
* `TauCeti.SpinPolarizationData.isOrtho_basis_dualVector`: off the diagonal a basis vector is
  orthogonal to a dual vector.
* `TauCeti.SpinPolarizationData.dualBasis_apply`: the dual basis has `dualVector` as its underlying
  family.
* `TauCeti.SpinPolarizationData.finrank_line_le_one`: over any commutative ring the remainder is
  at most a line.
* `TauCeti.SpinPolarizationData.finrank_W'_eq_finrank_W` and
  `TauCeti.SpinPolarizationData.finrank_eq_two_mul_finrank_W_add_finrank_line`: over a field the
  isotropic summands have the same `finrank`, and a finite-dimensional polarized space has dimension
  `2 · dim W + dim line`.
* `TauCeti.SpinPolarizationData.line_eq_bot_of_even_finrank`,
  `TauCeti.SpinPolarizationData.even_finrank_of_line_eq_bot` and
  `TauCeti.SpinPolarizationData.finrank_W_eq_of_finrank_eq_two_mul`: in even dimension the remainder
  vanishes, and conversely, and the isotropic summand has half the dimension.
* `TauCeti.SpinPolarizationData.finrank_W_eq_of_finrank_eq_two_mul_add_one` and
  `TauCeti.SpinPolarizationData.finrank_line_eq_one_of_finrank_eq_two_mul_add_one`: in dimension
  `2l + 1` the isotropic summand again has dimension `l`, and the remainder is exactly a line.
* `TauCeti.SpinPolarizationData.lineCoordinate_surjective_of_ne_bot`: over a field the coordinate
  of a nonzero remainder takes every scalar value.
* `TauCeti.SpinPolarizationData.nondegenerate` and
  `TauCeti.SpinPolarizationData.nondegenerate_of_line_eq_bot`: a polarized quadratic form is
  nondegenerate, as soon as `2` is a regular scalar of a reduced ring in general and
  unconditionally when there is no remainder.
-/

public section

namespace TauCeti

universe u v v₁ v₂ w

/-- A **polarization** of a quadratic space `(V, Q)`: a decomposition `V = W ⊕ W' ⊕ line` into two
isotropic submodules, paired by the polar form so that `W'` is identified with the dual of `W` and
no nonzero vector of `W` pairs to zero with all of `W'`, and an orthogonal remainder embedded in
the scalar line by a coordinate whose square is `Q`. It is the data from which the
exterior model `⋀·W` of a spin representation is built. -/
@[ext]
structure SpinPolarizationData {K : Type u} [CommRing K] {V : Type v}
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) where
  /-- The isotropic subspace used for exterior multiplication. -/
  W : Submodule K V
  /-- The complementary isotropic subspace used for contraction. -/
  W' : Submodule K V
  /-- The orthogonal remainder, embedded in the scalar line by `lineCoordinate`. -/
  line : Submodule K V
  /-- The direct-sum coordinates of the quadratic space. -/
  decompositionEquiv : ((W × W') × line) ≃ₗ[K] V
  /-- The decomposition equivalence adds the three components in the ambient module. -/
  decompositionEquiv_apply :
    ∀ x, decompositionEquiv x = (x.1.1 : V) + x.1.2 + x.2
  /-- The first summand is isotropic. -/
  isotropic_W : ∀ x : W, Q x = 0
  /-- The second summand is isotropic. -/
  isotropic_W' : ∀ y : W', Q y = 0
  /-- The polar form identifies the second summand with the dual of the first. -/
  pairingEquiv : W' ≃ₗ[K] Module.Dual K W
  /-- The pairing equivalence is evaluation by the polar form. -/
  pairingEquiv_apply :
    ∀ (y : W') (x : W), pairingEquiv y x = QuadraticMap.polar Q x y
  /-- The polar pairing has trivial left radical. -/
  pairing_separatingLeft :
    ∀ x : W, (∀ y : W', QuadraticMap.polar Q x y = 0) → x = 0
  /-- The coordinate on the at-most-one-dimensional remainder. -/
  lineCoordinate : line →ₗ[K] K
  /-- The remainder embeds in the scalar line through its coordinate. -/
  lineCoordinate_injective : Function.Injective lineCoordinate
  /-- The quadratic form on the remainder is the square of its coordinate. -/
  lineCoordinate_sq : ∀ z : line, lineCoordinate z * lineCoordinate z = Q z
  /-- The remainder is orthogonal to the first isotropic summand. -/
  line_orthogonal_W :
    ∀ z : line, ∀ x : W, QuadraticMap.polar Q z x = 0
  /-- The remainder is orthogonal to the second isotropic summand. -/
  line_orthogonal_W' :
    ∀ z : line, ∀ y : W', QuadraticMap.polar Q z y = 0

attribute [simp, grind =] SpinPolarizationData.decompositionEquiv_apply
  SpinPolarizationData.isotropic_W SpinPolarizationData.isotropic_W'
  SpinPolarizationData.pairingEquiv_apply SpinPolarizationData.lineCoordinate_sq
  SpinPolarizationData.line_orthogonal_W SpinPolarizationData.line_orthogonal_W'

namespace SpinPolarizationData

/-- Recover the three components of a vector assembled from polarization coordinates. -/
@[simp, grind =]
theorem decompositionEquiv_symm_apply {K : Type u} [CommRing K] {V : Type v}
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    (x : P.W) (y : P.W') (z : P.line) :
    P.decompositionEquiv.symm ((x : V) + (y : V) + (z : V)) = ((x, y), z) := by
  apply P.decompositionEquiv.injective
  rw [P.decompositionEquiv.apply_symm_apply, P.decompositionEquiv_apply]

/-- A vector of the first isotropic summand has only that coordinate. -/
@[simp, grind =]
theorem decompositionEquiv_symm_coe_W {K : Type u} [CommRing K] {V : Type v}
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    (x : P.W) : P.decompositionEquiv.symm (x : V) = ((x, 0), 0) := by
  simpa using P.decompositionEquiv_symm_apply x 0 0

/-- A vector of the second isotropic summand has only that coordinate. -/
@[simp, grind =]
theorem decompositionEquiv_symm_coe_W' {K : Type u} [CommRing K] {V : Type v}
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    (y : P.W') : P.decompositionEquiv.symm (y : V) = ((0, y), 0) := by
  simpa using P.decompositionEquiv_symm_apply 0 y 0

/-- A vector of the orthogonal remainder has only that coordinate. -/
@[simp, grind =]
theorem decompositionEquiv_symm_coe_line {K : Type u} [CommRing K] {V : Type v}
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    (z : P.line) : P.decompositionEquiv.symm (z : V) = ((0, 0), z) := by
  simpa using P.decompositionEquiv_symm_apply 0 0 z

/-- The polar pairing has trivial right radical. -/
theorem pairing_separatingRight {K : Type u} [CommRing K] {V : Type v}
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    (y : P.W') (hy : ∀ x : P.W, QuadraticMap.polar Q x y = 0) : y = 0 := by
  apply P.pairingEquiv.injective
  ext x
  simp only [P.pairingEquiv_apply, hy x, map_zero, LinearMap.zero_apply]

/-- **Polarization data are determined by their summands and remainder coordinate.** The
decomposition and pairing equivalences are forced by their defining equations, so two
polarizations with the same three summands agree once their remainder coordinates do. The
coordinate itself is not forced by the summands: its negative is again a remainder coordinate. -/
theorem ext_of_lineCoordinate {K : Type u} [CommRing K] {V : Type v}
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {P P' : SpinPolarizationData Q}
    (hW : P.W = P'.W) (hW' : P.W' = P'.W') (hline : P.line = P'.line)
    (hcoord : ∀ z : P.line, P'.lineCoordinate ⟨z, hline ▸ z.property⟩ = P.lineCoordinate z) :
    P = P' := by
  revert hW hW' hline hcoord
  obtain ⟨W, W', line, d, hd, -, -, p, hp, -, c, -, -, -, -⟩ := P
  obtain ⟨_, _, _, d', hd', -, -, p', hp', -, c', -, -, -, -⟩ := P'
  intro hW hW' hline hcoord
  dsimp only at hW hW' hline hcoord
  subst hW hW' hline
  obtain rfl : d = d' := LinearEquiv.ext fun x ↦ by rw [hd, hd']
  obtain rfl : p = p' := LinearEquiv.ext fun y ↦ LinearMap.ext fun x ↦ by rw [hp, hp']
  obtain rfl : c = c' := LinearMap.ext fun z ↦ (hcoord z).symm
  rfl

section Isotropic

variable {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-! ### The polar form vanishes on each isotropic summand -/

/-- The polar form vanishes on the first isotropic summand of a polarization. -/
theorem polar_W_eq_zero (x y : P.W) : QuadraticMap.polar Q (x : V) (y : V) = 0 := by
  have h : Q ((x : V) + (y : V)) = 0 := by simpa using P.isotropic_W (x + y)
  simp [QuadraticMap.polar, h]

/-- The polar form vanishes on the second isotropic summand of a polarization. -/
theorem polar_W'_eq_zero (x y : P.W') : QuadraticMap.polar Q (x : V) (y : V) = 0 := by
  have h : Q ((x : V) + (y : V)) = 0 := by simpa using P.isotropic_W' (x + y)
  simp [QuadraticMap.polar, h]

/-! ### The remainder is orthogonal to both isotropic summands -/

/-- A vector of the first isotropic summand is orthogonal to the remainder. -/
theorem isOrtho_W_line (x : P.W) (z : P.line) : Q.IsOrtho (x : V) (z : V) := by
  rw [← QuadraticMap.isOrtho_polarBilin, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_comm]
  exact P.line_orthogonal_W z x

/-- The remainder is orthogonal to the second isotropic summand. -/
theorem isOrtho_line_W' (z : P.line) (y : P.W') : Q.IsOrtho (z : V) (y : V) := by
  rw [← QuadraticMap.isOrtho_polarBilin, QuadraticMap.polarBilin_apply_apply]
  exact P.line_orthogonal_W' z y

/-! ### The dual isotropic vectors of a basis -/

variable {ι : Type*} [DecidableEq ι] (b : Module.Basis ι K P.W)

/-- The vector of the second isotropic summand `W'` dual to the `i`-th basis vector of `W`: the
polarization pairing identifies `W'` with the dual of `W`, and this is the vector matching the
`i`-th coordinate functional. -/
noncomputable def dualVector (i : ι) : P.W' :=
  P.pairingEquiv.symm (b.coord i)

omit [DecidableEq ι] in
/-- The dual vector of the `i`-th basis vector pairs with `W` as the `i`-th coordinate
functional. -/
@[simp]
theorem pairingEquiv_dualVector (i : ι) : P.pairingEquiv (P.dualVector b i) = b.coord i :=
  P.pairingEquiv.apply_symm_apply _

section DualBasis

variable [Finite ι]

/-- The basis of the second isotropic summand dual to `b` under the polarization pairing. -/
noncomputable def dualBasis : Module.Basis ι K P.W' :=
  b.dualBasis.map P.pairingEquiv.symm

/-- The dual basis consists of the dual vectors. -/
@[simp]
theorem dualBasis_apply (i : ι) : P.dualBasis b i = P.dualVector b i := by
  rw [dualBasis, Module.Basis.map_apply]
  apply P.pairingEquiv.injective
  rw [P.pairingEquiv.apply_symm_apply, P.pairingEquiv_dualVector]
  exact congrFun b.coe_dualBasis i

end DualBasis

/-- The dual vectors pair with the basis of `W` by the Kronecker delta. -/
@[simp]
theorem polar_dualVector (i j : ι) :
    QuadraticMap.polar Q (b j : V) (P.dualVector b i : V) = if j = i then 1 else 0 := by
  rw [← P.pairingEquiv_apply (P.dualVector b i) (b j), pairingEquiv_dualVector]
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

omit [DecidableEq ι] in
/-- A basis vector of `W` pairs with its own dual vector to `1`. -/
theorem polar_dualVector_self (i : ι) :
    QuadraticMap.polar Q (b i : V) (P.dualVector b i : V) = 1 := by
  classical
  simp

omit [DecidableEq ι] in
/-- Off the diagonal a basis vector of `W` is orthogonal to a dual vector. -/
theorem isOrtho_basis_dualVector {i j : ι} (hij : i ≠ j) :
    Q.IsOrtho (b i : V) (P.dualVector b j : V) := by
  classical
  rw [← QuadraticMap.isOrtho_polarBilin, QuadraticMap.polarBilin_apply_apply,
    P.polar_dualVector b j i]
  simp [hij]

end Isotropic

/-! ### Transport along an isometric embedding -/

section Transport

variable {K : Type u} [CommRing K] {V₁ : Type v₁} [AddCommGroup V₁] [Module K V₁]
  {V₂ : Type v₂} [AddCommGroup V₂] [Module K V₂]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
  (P₁ : SpinPolarizationData Q₁) (P₂ : SpinPolarizationData Q₂)
  {ι : Type w} (b₁ : Module.Basis ι K P₁.W) (b₂ : Module.Basis ι K P₂.W)
  {f : Q₁ →qᵢ Q₂}

/-- An isometry matching the bases of the first isotropic summands acts on that summand through
the induced linear equivalence. -/
theorem apply_coe_eq_basisEquiv (hb : ∀ i, f (b₁ i) = b₂ i) (w : P₁.W) :
    f w = (b₁.equiv b₂ (Equiv.refl ι) w : V₂) := by
  have h : f.toLinearMap ∘ₗ P₁.W.subtype =
      P₂.W.subtype ∘ₗ (b₁.equiv b₂ (Equiv.refl ι)).toLinearMap :=
    b₁.ext fun i => by simp [hb]
  exact LinearMap.congr_fun h w

/-- An isometry matching the bases of the first isotropic summands and carrying the second
isotropic summand into the second one matches their dual vectors. -/
theorem apply_dualVector (hb : ∀ i, f (b₁ i) = b₂ i)
    (hW' : ∀ y : P₁.W', f y ∈ P₂.W') (i : ι) :
    f (P₁.dualVector b₁ i) = P₂.dualVector b₂ i := by
  classical
  have h : (⟨f (P₁.dualVector b₁ i), hW' _⟩ : P₂.W') = P₂.dualVector b₂ i := by
    apply P₂.pairingEquiv.injective
    refine b₂.ext fun j => ?_
    rw [pairingEquiv_dualVector, P₂.pairingEquiv_apply, ← hb,
      QuadraticMap.Isometry.polar_apply]
    simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  exact congrArg Subtype.val h

/-- The remainder vector is orthogonal to the image of the embedding. -/
theorem polar_apply_line (z : P₂.line) (hline : P₁.line = ⊥) (hb : ∀ i, f (b₁ i) = b₂ i)
    (hW' : ∀ y : P₁.W', f y ∈ P₂.W') (v : V₁) :
    QuadraticMap.polar Q₂ (f v) (z : V₂) = 0 := by
  obtain ⟨⟨⟨w, y⟩, l⟩, rfl⟩ := P₁.decompositionEquiv.surjective v
  have hl : (l : V₁) = 0 := by simpa [hline] using l.property
  rw [QuadraticMap.polar_comm, P₁.decompositionEquiv_apply]
  simp [hl, QuadraticMap.polar_add_right, apply_coe_eq_basisEquiv P₁ P₂ b₁ b₂ hb,
    P₂.line_orthogonal_W' z ⟨f y, hW' y⟩]

end Transport

/-- **A vector orthogonal to the whole space lies in the orthogonal remainder.** -/
private theorem mem_line_of_polarBilin_eq_zero {K : Type u} [CommRing K] {V : Type v}
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (P : SpinPolarizationData Q) {v : V} (hv : Q.polarBilin v = 0) : v ∈ P.line := by
  let x := (P.decompositionEquiv.symm v).1.1
  let y := (P.decompositionEquiv.symm v).1.2
  let z := (P.decompositionEquiv.symm v).2
  have hdecomp : (x : V) + (y : V) + (z : V) = v := by
    rw [← P.decompositionEquiv_apply]
    exact P.decompositionEquiv.apply_symm_apply v
  have hWW (a b : P.W) : QuadraticMap.polar Q (a : V) b = 0 := P.polar_W_eq_zero a b
  have hW'W' (a b : P.W') : QuadraticMap.polar Q (a : V) b = 0 := P.polar_W'_eq_zero a b
  have hx : x = 0 := by
    apply P.pairing_separatingLeft
    intro b
    have h := LinearMap.congr_fun hv (b : V)
    simpa only [QuadraticMap.polarBilin_apply_apply, ← hdecomp,
      QuadraticMap.polar_add_left, hW'W', P.line_orthogonal_W', LinearMap.zero_apply,
      add_zero] using h
  have hy : y = 0 := by
    apply P.pairing_separatingRight
    intro a
    have h := LinearMap.congr_fun hv (a : V)
    simpa only [QuadraticMap.polarBilin_apply_apply, ← hdecomp,
      QuadraticMap.polar_add_left, hWW, P.line_orthogonal_W, LinearMap.zero_apply,
      add_zero, zero_add, QuadraticMap.polar_comm Q y a] using h
  rw [← hdecomp, hx, hy]
  simp

/-- A polarization without an orthogonal remainder has nondegenerate quadratic form. -/
theorem nondegenerate_of_line_eq_bot {K : Type u} [CommRing K] {V : Type v}
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (P : SpinPolarizationData Q) (hline : P.line = ⊥) : Q.Nondegenerate := by
  refine QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
    (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
  simpa [hline] using P.mem_line_of_polarBilin_eq_zero hv

/-- **A polarization has nondegenerate quadratic form**, whatever its orthogonal remainder, over a
reduced ring in which `2` is a regular scalar. So over such a ring nondegeneracy never needs to be
assumed alongside polarization data. When the remainder vanishes,
`TauCeti.SpinPolarizationData.nondegenerate_of_line_eq_bot` gives the same conclusion with neither
hypothesis. -/
theorem nondegenerate {K : Type u} [CommRing K] [IsReduced K]
    {V : Type v} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (P : SpinPolarizationData Q) (h2 : IsSMulRegular K (2 : K)) : Q.Nondegenerate := by
  refine QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
    (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
  let z : P.line := ⟨v, P.mem_line_of_polarBilin_eq_zero hv⟩
  have hQz : Q v = 0 := by
    refine h2.right_eq_zero_of_smul ?_
    simpa only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
      LinearMap.zero_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] using
      LinearMap.congr_fun hv v
  have hcoord : P.lineCoordinate z = 0 := by
    have h : P.lineCoordinate z ^ 2 = 0 := by
      rw [pow_two, P.lineCoordinate_sq]
      exact hQz
    exact eq_zero_of_pow_eq_zero h
  exact congrArg Subtype.val (P.lineCoordinate_injective (by simpa using hcoord) :
    z = (0 : P.line))

/-- **The orthogonal remainder of a polarization is at most a line**, over any commutative
ring. -/
theorem finrank_line_le_one {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q) :
    Module.finrank K P.line ≤ 1 := by
  nontriviality K
  have h := LinearMap.finrank_le_finrank_of_injective (f := P.lineCoordinate)
    P.lineCoordinate_injective
  simpa using h

section Dimension

open Module

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-! ### The dimensions of the three summands

A polarization is a decomposition `V = W ⊕ W' ⊕ L` in which the polar form identifies `W'` with the
dual of `W` and `L` sits inside the scalar line. The first fact gives the two isotropic summands the
same `finrank` and the second, `finrank_line_le_one` above, bounds the remainder by one dimension,
so for finite-dimensional `V` the dimension of `V` determines the dimension of `W` up to the parity
of `finrank V`. -/

/-- **The two isotropic summands of a polarization have the same `finrank`.** So they have the same
dimension when `W` is finite-dimensional; when `W` is infinite-dimensional both sides are `0`. -/
theorem finrank_W'_eq_finrank_W : finrank K P.W' = finrank K P.W := by
  rw [P.pairingEquiv.finrank_eq, Subspace.dual_finrank_eq]

/-- **A nonzero orthogonal remainder is coordinatized onto the scalars**: its coordinate takes every
value in the base field. -/
theorem lineCoordinate_surjective_of_ne_bot (hline : P.line ≠ ⊥) :
    Function.Surjective P.lineCoordinate :=
  LinearMap.surjective fun h0 => hline ((Submodule.eq_bot_iff _).2 fun z hz => by
    simpa using P.lineCoordinate_injective (a₁ := ⟨z, hz⟩) (a₂ := 0) (by simp [h0]))

variable [FiniteDimensional K V]

/-- **The dimension of a polarized quadratic space**: twice the dimension of the isotropic summand
`W`, plus the dimension of the remainder. Together with `finrank_line_le_one` this pins
`finrank W` to `finrank V / 2`. -/
theorem finrank_eq_two_mul_finrank_W_add_finrank_line :
    finrank K V = 2 * finrank K P.W + finrank K P.line := by
  rw [← P.decompositionEquiv.finrank_eq, finrank_prod, finrank_prod, P.finrank_W'_eq_finrank_W]
  ring

/-- **In even dimension a polarization has no remainder.** This is the hypothesis under which the
exterior parity of `⋀·W` splits the spin representation into its two half-spin
representations. -/
theorem line_eq_bot_of_even_finrank (h : Even (finrank K V)) : P.line = ⊥ := by
  obtain ⟨m, hm⟩ := h
  have h₁ := P.finrank_line_le_one
  have h₂ := P.finrank_eq_two_mul_finrank_W_add_finrank_line
  exact Submodule.finrank_eq_zero.1 (by omega)

omit [FiniteDimensional K V] in
/-- **A polarization with no remainder has even dimension.** For finite-dimensional `V` this is the
converse of `SpinPolarizationData.line_eq_bot_of_even_finrank`, so the even-dimensional theory can
be stated with the single hypothesis `P.line = ⊥` that the parity splitting of the spinor module
needs. No finiteness hypothesis is required: an infinite-dimensional `V` has `finrank K V = 0`,
which is even, so in that case the conclusion carries no information about an even finite
dimension. -/
theorem even_finrank_of_line_eq_bot (hline : P.line = ⊥) : Even (finrank K V) := by
  by_cases hV : FiniteDimensional K V
  swap
  · rw [finrank_of_not_finite hV]
    exact ⟨0, rfl⟩
  have h := P.finrank_eq_two_mul_finrank_W_add_finrank_line
  rw [hline, finrank_bot] at h
  exact ⟨finrank K P.W, by omega⟩

omit [FiniteDimensional K V] in
/-- **In even dimension the isotropic summand has half the dimension.** The isotropic summand `W`
of a polarization of a `2l`-dimensional space has dimension `l`. For finite-dimensional `V` this
is the type `Dₗ` case, where the spinor module `⋀·W` has dimension `2ˡ`. No finiteness hypothesis
is required: an infinite-dimensional `V` has `finrank K V = 0`, forcing `l = 0`, and then `W` is
infinite-dimensional too, so `finrank K P.W = 0`; this degenerate case says nothing about the
spinor module. -/
theorem finrank_W_eq_of_finrank_eq_two_mul {l : ℕ} (hV : finrank K V = 2 * l) :
    finrank K P.W = l := by
  by_cases hfd : FiniteDimensional K V
  swap
  · -- Infinite-dimensional `V` forces `l = 0`, and then `W` is infinite-dimensional too.
    rw [finrank_of_not_finite hfd] at hV
    have hW : ¬ Module.Finite K P.W := fun hW ↦ hfd <| by
      have : Module.Finite K P.W' := .equiv P.pairingEquiv.symm
      have : Module.Finite K P.line := .of_injective P.lineCoordinate P.lineCoordinate_injective
      exact .equiv P.decompositionEquiv
    rw [finrank_of_not_finite hW]
    omega
  have h₁ := P.finrank_line_le_one
  have h₂ := P.finrank_eq_two_mul_finrank_W_add_finrank_line
  omega

omit [FiniteDimensional K V] in
/-- **In odd dimension the isotropic summand again has half the dimension, rounded down.** The
isotropic summand `W` of a polarization of a `2l + 1`-dimensional space has dimension `l`, the odd
dimension being taken up by the remainder. This is the type `Bₗ` case, where the spinor module
`⋀·W` again has dimension `2ˡ` but the parity splitting is not one of representations. -/
theorem finrank_W_eq_of_finrank_eq_two_mul_add_one {l : ℕ} (hV : finrank K V = 2 * l + 1) :
    finrank K P.W = l := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have h₁ := P.finrank_line_le_one
  have h₂ := P.finrank_eq_two_mul_finrank_W_add_finrank_line
  omega

omit [FiniteDimensional K V] in
/-- **In odd dimension the remainder is exactly a line.** It is spanned by an anisotropic vector,
whose action mixes the two exterior parities of the spinor module, which is why they are not
subrepresentations in the type `Bₗ` case. -/
theorem finrank_line_eq_one_of_finrank_eq_two_mul_add_one {l : ℕ} (hV : finrank K V = 2 * l + 1) :
    finrank K P.line = 1 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have h₁ := P.finrank_line_le_one
  have h₂ := P.finrank_eq_two_mul_finrank_W_add_finrank_line
  omega

end Dimension

end SpinPolarizationData

end TauCeti
