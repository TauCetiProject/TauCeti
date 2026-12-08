/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Convolution
public import TauCeti.RingTheory.NovikovSeries.Grading
public import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# Pairings of vector-valued Novikov series

Let `H` be a commutative additive monoid with a period homomorphism `N : H →+ ℝ`, let `R` be a
commutative semiring and `p : V → W → R` an `R`-bilinear pairing. Novikov series with coefficients
in `V` and in `W` pair into the Novikov ring `Λ = NovikovSeries R H N` by convolution along `p`,

`⟨v, w⟩_h = ∑_(u + u' = h) p (v_u) (w_u')`,

a finite sum. For a closed symplectic manifold `X`, with `H = H₂(X; ℤ)` and its area homomorphism,
and `V = W = H^*(X; ℚ)` with its Poincaré pairing, this is the pairing of the completed state
module `V ⊗̂ Λ_ω` of Gromov–Witten theory into its Novikov ring, through which the quantum product
is read off the three-point classes.

* **Bilinearity.** The pairing is bilinear over `Λ`, for the action
  `TauCeti.NovikovSeries.module` of `Λ` on vector-valued series
  (`TauCeti.NovikovSeries.pairing`). Monomials pair by adding exponents
  (`TauCeti.NovikovSeries.pairing_single_single`), and the pairing of the flipped map is the
  flipped pairing (`TauCeti.NovikovSeries.pairing_flip`).
* **Gram matrix.** For finite bases `b` of `V` and `c` of `W`, the vectors of the bases
  `TauCeti.NovikovSeries.basis` of constant series pair to the constants `p (b i) (c j)`
  (`TauCeti.NovikovSeries.pairing_basis_basis`). So the Gram matrix of the extended pairing in
  these bases is the Gram matrix of `p` with constant entries
  (`TauCeti.NovikovSeries.toMatrix₂_pairing`).
* **Perfectness.** Over a commutative ring, for bases of `V` and `W` indexed by the same finite
  type, the extended pairing is perfect over `Λ` exactly when `p` is perfect over `R`
  (`TauCeti.NovikovSeries.isPerfPair_pairing_iff`), although `Λ` need not be a field or a domain:
  both say that the determinant of the Gram matrix of `p` is a unit of `R`. In particular the
  extension of a perfect pairing of a finite free module is perfect
  (`TauCeti.NovikovSeries.isPerfPair_pairing`).
* **Degree.** If `V` and `W` are graded by submodules, the exponents carry an additive degree `δ`
  and `p` has degree `-n`, vanishing on `V^i × W^j` unless `i + j = n`, then the pairing of series
  of degrees `i` and `j`, in the sense of `TauCeti.NovikovSeries.gradeByCoeff`, is homogeneous of
  degree `i + j - n` in the Novikov ring (`TauCeti.NovikovSeries.pairing_mem_gradeBy`). For the
  Poincaré pairing of a closed manifold of dimension `2m`, with `δ A = 2 c₁(A)`, the extended
  pairing lowers degrees by `2m`.

## Main definitions

* `TauCeti.NovikovSeries.pairing`: the extension of a bilinear pairing to Novikov series, bilinear
  over the Novikov ring.

## Main results

* `TauCeti.NovikovSeries.toMatrix₂_pairing`: its Gram matrix is the constant Gram matrix of `p`.
* `TauCeti.NovikovSeries.isPerfPair_pairing_iff`, `TauCeti.NovikovSeries.isPerfPair_pairing`:
  the extension is perfect exactly when `p` is.
* `TauCeti.NovikovSeries.pairing_mem_gradeBy`: the extension of a pairing of degree `-n` lowers
  degrees by `n`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 11.1 (quantum cohomology with Novikov
  coefficients and its Poincaré pairing).
-/

public section

noncomputable section

namespace TauCeti

namespace NovikovSeries

section Bilinear

variable {R H : Type*} [CommSemiring R] [AddCommMonoid H] {N : H →+ ℝ} {V W : Type*}
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] (p : V →ₗ[R] W →ₗ[R] R)

/-- **The pairing of Novikov series along a bilinear pairing.** For `p : V → W → R`, the Novikov
series with coefficients in `V` and `W` pair into the Novikov ring by convolution along `p`:
the coefficient of `pairing p v w` at `h` is `∑_(u + u' = h) p (v_u) (w_u')`
(`TauCeti.NovikovSeries.coeff_convolutionₗ`). Over a commutative exponent monoid it is bilinear
for the action `TauCeti.NovikovSeries.module` of the Novikov ring. -/
def pairing :
    letI := module R V N
    letI := module R W N
    NovikovSeries V H N →ₗ[NovikovSeries R H N] NovikovSeries W H N →ₗ[NovikovSeries R H N]
      NovikovSeries R H N :=
  letI := module R V N
  letI := module R W N
  LinearMap.mk₂ _ (fun v w => convolutionₗ p v w)
    (fun v v' w => by rw [map_add, LinearMap.add_apply])
    (fun c v w => by
      -- the action of the Novikov ring on itself is convolution along the multiplication of `R`
      rw [convolutionₗ_smul_left, smul_eq_convolution, smul_eq_mul, mul_eq_convolution,
        show smulAddHom R R = AddMonoidHom.mul from
          AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => smul_eq_mul x y])
    (fun v w w' => map_add _ w w')
    (fun c v w => by
      -- the action of the Novikov ring on itself is convolution along the multiplication of `R`
      rw [convolutionₗ_smul_right, smul_eq_convolution, smul_eq_mul, mul_eq_convolution,
        show smulAddHom R R = AddMonoidHom.mul from
          AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => smul_eq_mul x y])

/-- The pairing over the Novikov ring is the convolution along `p`. -/
@[simp]
theorem pairing_apply (v : NovikovSeries V H N) (w : NovikovSeries W H N) :
    letI := module R V N
    letI := module R W N
    pairing p v w = convolutionₗ p v w :=
  (rfl)

/-- Monomials pair by adding exponents: `⟨x e^g, y e^g'⟩ = p x y e^(g + g')`. -/
theorem pairing_single_single (g g' : H) (x : V) (y : W) :
    letI := module R V N
    letI := module R W N
    pairing p (single g x : NovikovSeries V H N) (single g' y) = single (g + g') (p x y) :=
  convolutionₗ_single_single p g g' x y

/-- The pairing of the flipped map is the flipped pairing. -/
theorem pairing_flip :
    letI := module R V N
    letI := module R W N
    pairing (N := N) p.flip = (pairing p).flip := by
  let := module R V N
  let := module R W N
  exact LinearMap.ext₂ fun w v => convolutionₗ_flip p v w

end Bilinear

section Basis

variable {R H : Type*} [CommSemiring R] [AddCommMonoid H] {N : H →+ ℝ} {V W : Type*}
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] (p : V →ₗ[R] W →ₗ[R] R)
  {ι κ : Type*} [Finite ι] [Finite κ] (b : Module.Basis ι R V) (c : Module.Basis κ R W)

/-- The constant series of two basis vectors pair to the constant `p (b i) (c j)`. -/
theorem pairing_basis_basis (i : ι) (j : κ) :
    letI := module R V N
    letI := module R W N
    pairing p (basis (N := N) b i) (basis (N := N) c j) =
      algebraMap R (NovikovSeries R H N) (p (b i) (c j)) := by
  rw [basis_apply, basis_apply, pairing_single_single, add_zero, algebraMap_self_apply]

/-- **The Gram matrix of the extended pairing.** In the bases of constant series, the Gram matrix
of the pairing over the Novikov ring is the Gram matrix of `p`, with constant entries. -/
theorem toMatrix₂_pairing [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    letI := module R V N
    letI := module R W N
    LinearMap.toMatrix₂ (basis (N := N) b) (basis (N := N) c) (pairing p) =
      (LinearMap.toMatrix₂ b c p).map (algebraMap R (NovikovSeries R H N)) := by
  ext i j
  simp only [LinearMap.toMatrix₂_apply, Matrix.map_apply, pairing_basis_basis]

end Basis

section Perfect

variable {R H : Type*} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ} {V W : Type*}
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (p : V →ₗ[R] W →ₗ[R] R)

/-- **Perfectness of the extended pairing.** For bases of `V` and `W` indexed by the same finite
type, the pairing of Novikov series along `p` is perfect over the Novikov ring exactly when `p` is
perfect over `R`; both say that the Gram matrix of `p` has unit determinant in `R`, although the
Novikov ring need not be a field or a domain. -/
theorem isPerfPair_pairing_iff {ι : Type*} [Finite ι] (b : Module.Basis ι R V)
    (c : Module.Basis ι R W) :
    letI := module R V N
    letI := module R W N
    (pairing (N := N) p).IsPerfPair ↔ p.IsPerfPair := by
  classical
  have := Fintype.ofFinite ι
  let := module R V N
  let := module R W N
  have hdet : IsUnit (LinearMap.toMatrix₂ (basis (N := N) b) (basis (N := N) c)
      (pairing p)).det ↔ IsUnit (LinearMap.toMatrix₂ b c p).det := by
    rw [toMatrix₂_pairing, ← RingHom.mapMatrix_apply, ← RingHom.map_det, algebraMap_self_apply,
      isUnit_single_zero_iff]
  refine ⟨fun h => b.isPerfPair_of_isUnit_det c p (hdet.1 ?_), fun h =>
    (basis (N := N) b).isPerfPair_of_isUnit_det (basis c) _
      (hdet.2 (b.isUnit_det_of_isPerfPair c p h))⟩
  exact (basis (N := N) b).isUnit_det_of_isPerfPair (basis c) _ h

/-- **The extension of a perfect pairing is perfect.** A perfect pairing of a finite free module
`V` with `W` extends to a perfect pairing of the Novikov series with coefficients in `V` and `W`
over the Novikov ring. -/
theorem isPerfPair_pairing [p.IsPerfPair] [Module.Free R V] [Module.Finite R V] :
    letI := module R V N
    letI := module R W N
    (pairing (N := N) p).IsPerfPair := by
  classical
  let b := Module.Free.chooseBasis R V
  exact (isPerfPair_pairing_iff p b (p.flip.leftDualBasis b)).2 inferInstance

end Perfect

section Grading

variable {R H : Type*} [CommSemiring R] [AddCommMonoid H] {N : H →+ ℝ} {V W : Type*}
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] (p : V →ₗ[R] W →ₗ[R] R)
  {Γ : Type*} [AddCommGroup Γ] {𝒱 : Γ → Submodule R V} {𝒲 : Γ → Submodule R W}

/-- **The extended pairing lowers degrees by `n`.** Let `p` have degree `-n` for gradings `𝒱`, `𝒲`
of `V` and `W`: it vanishes on `𝒱 i × 𝒲 j` unless `i + j = n`. For an additive degree `δ` of the
exponents, the pairing of series of degrees `i` and `j` is homogeneous of degree `i + j - n` in the
Novikov ring. -/
theorem pairing_mem_gradeBy {n : Γ} (hp : ∀ i j, i + j ≠ n → ∀ x ∈ 𝒱 i, ∀ y ∈ 𝒲 j, p x y = 0)
    (δ : H →+ Γ) {i j : Γ} {v : NovikovSeries V H N} {w : NovikovSeries W H N}
    (hv : v ∈ gradeByCoeff N 𝒱 δ i) (hw : w ∈ gradeByCoeff N 𝒲 δ j) :
    letI := module R V N
    letI := module R W N
    pairing p v w ∈ gradeBy R N δ (i + j - n) := by
  rw [mem_gradeBy_iff]
  intro h hh
  by_contra hne
  rw [mem_support, pairing_apply, coeff_convolutionₗ] at hh
  refine hh (Finset.sum_eq_zero fun t ht => hp _ _ ?_ _ (mem_gradeByCoeff.1 hv t.1) _
    (mem_gradeByCoeff.1 hw t.2))
  intro heq
  refine hne ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← ((Set.Finite.mem_toFinset _).1 ht).1, map_add,
    ← heq]
  abel

end Grading

end NovikovSeries

end TauCeti
