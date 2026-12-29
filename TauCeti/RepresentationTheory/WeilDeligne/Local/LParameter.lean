/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.RepresentationTheory.Langlands.LParameter.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Local.CocycleExponential
import TauCeti.RepresentationTheory.Langlands.LParameter.Weil.Basic
import TauCeti.RepresentationTheory.WeilDeligne.Local.FGContinuous

/-!
# L-parameters over `ℚ_ℓ` are Weil–Deligne parameters

Let `K` be a nonarchimedean local field, and let `ℓ` be a prime different from the residue
characteristic. Let `G = Spec H` be an affine group of finite type over `ℚ_ℓ`, for example the dual
group of a reductive group over `K`, and let the Weil group `W_K` act on `G` through a continuous
homomorphism `η : W_K → Q` to a finite discrete group `Q`. Let `Λ` be a commutative `ℚ_ℓ`-algebra.
It carries no topology, and it can have nilpotent elements.

An L-parameter with values in `G(Λ)` (`TauCeti.LParameter`) is a crossed cocycle `φ : W_K → G(Λ)`
that is continuous in the sense of Fargues and Scholze. A Weil–Deligne parameter
(`TauCeti.LocalCrossedWeilDeligneParameter`) is a pair of a crossed cocycle `φ₀`, trivial on an open
subgroup, and a `Λ`-point `N` of the nilpotent cone of the Lie algebra with
`Ad (φ₀ w) (w • N) = q ^ deg w • N`, where `q` is the order of the residue field of `K` and `deg` is
the arithmetic degree `TauCeti.ClassFieldTheory.weilDegree`. An isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ` and
an element `Φ` of `W_K` with `deg Φ = 1`, that is, an arithmetic Frobenius lift, give the tame
coordinate `τ : W_K → ℤ_ℓ`. This file shows that the two notions are equivalent for this choice: `φ`
corresponds to `(φ₀, N)` with `φ w = exp (τ w • N) * φ₀ w`.

The equivalence is natural in `Λ` and equivariant for gauge by `G(Λ)`. So on points, it is the
`G`-equivariant isomorphism from the space of L-parameters to the space of Weil–Deligne parameters.
The monodromy `N` of an L-parameter does not depend on `Φ`, and it is rescaled by a unit of `ℤ_ℓ` if
`T` changes.

## Main declarations

* `TauCeti.LParameter.exists_hasExpMonodromy`: an L-parameter is `σ ↦ exp (t σ • N)` on an open
  subgroup of inertia, for the tame coordinate `t` of inertia.
* `TauCeti.LParameter.weilDeligneEquiv`: **the equivalence.**
* `TauCeti.LParameter.apply_eq_nilpotentConeExp_mul_cocycle` and
  `TauCeti.LParameter.cocycle_weilDeligneEquiv_apply`: the formulas for `φ` and for `φ₀`.
* `TauCeti.LParameter.weilDeligneEquiv_smul` and `TauCeti.LParameter.weilDeligneEquiv_map`: gauge
  and change of coefficients.
* `TauCeti.LParameter.monodromy_weilDeligneEquiv_eq_iff`: `N` is the monodromy of `φ` exactly when
  `φ` is `σ ↦ exp (t σ • N)` on an open subgroup of inertia.
* `TauCeti.LParameter.monodromy_weilDeligneEquiv_congr` and
  `TauCeti.LParameter.monodromy_weilDeligneEquiv_eq_smul`: the dependence of the monodromy on `Φ`
  and on `T`.
* `TauCeti.LParameter.weilDeligneEquiv_eq_nilpotentConeExp_smul`: the parameter `(φ₀, N)` depends on
  `Φ` only up to gauge: for `Φ'` in place of `Φ`, by the point `exp (-b • N)` with
  `b = τ' Φ / (1 - q)`, where `τ'` is the tame coordinate for `Φ'`.
* `TauCeti.LParameter.eq_smul_monodromy_weilDeligneEquiv`: the monodromy as a logarithm.
* `TauCeti.LParameter.exists_openSubgroup_forall_apply_eq_one_of_isCocomm`: for a commutative
  group, for example a torus, an L-parameter is trivial on an open subgroup.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Proposition VIII.2.5.
* X. Zhu, *Coherent sheaves on the stack of Langlands parameters*, arXiv:2008.02998, §3.1.
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.
-/

public section

noncomputable section

open CategoryTheory WithConv
open _root_.ValuativeRel
open scoped TensorProduct

namespace TauCeti

open ClassFieldTheory PadicTateTwist LocalCrossedWeilDeligneParameter

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
  (T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])
  {Φ : WeilGroup K} (hΦ : weilDegree K Φ = .ofAdd 1)
  {H : _root_.CommHopfAlgCat.{0} ℚ_[ℓ]} {Λ : Type*} [CommRing Λ] [Algebra ℚ_[ℓ] Λ] {Q : Type*}
  [Group Q] [TopologicalSpace Q] {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q}

/-- **The crossed cocycle of a Weil–Deligne parameter is an L-parameter.** Here `G` need not be of
finite type, and `Q` need not be finite or discrete. -/
theorem LocalCrossedWeilDeligneParameter.isCondensedFamily_tameCocycle
    [Module.Finite ℚ_[ℓ] (Bialgebra.CotangentSpace ℚ_[ℓ] H)]
    (D : LocalCrossedWeilDeligneParameter K ρ η Λ) : IsCondensedFamily (D.tameCocycle hℓ T hΦ) :=
  (CrossedCocycle.isCondensedFamily_iff_inertia _).2
    (D.hasExpMonodromy_tameCocycle hℓ T hΦ).fgContinuous_inertia

namespace LParameter

variable [Algebra.FiniteType ℚ_[ℓ] H] [Finite Q] [DiscreteTopology Q]

/-- **Grothendieck's monodromy theorem for L-parameters**: an L-parameter over `ℚ_ℓ` has exponential
monodromy for the tame coordinate of the Weil group. -/
theorem exists_hasExpMonodromy (φ : LParameter ρ η Λ) :
    ∃ N, φ.toCrossedCocycle.HasExpMonodromy
      (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N :=
  CrossedCocycle.exists_hasExpMonodromy_of_forall_fgContinuous hℓ T hΦ
    (η.toMonoidHom.continuous_iff_isOpen_ker.1 η.continuous)
    ((CrossedCocycle.isCondensedFamily_iff_inertia _).1 φ.isCondensedFamily')

variable (Λ ρ η) in
/-- **L-parameters over `ℚ_ℓ` are Weil–Deligne parameters.** The L-parameter `φ` corresponds to the
Weil–Deligne parameter `(φ₀, N)` with `φ w = exp (τ w • N) * φ₀ w` for the tame coordinate `τ` of
the Weil group. -/
def weilDeligneEquiv : LParameter ρ η Λ ≃ LocalCrossedWeilDeligneParameter K ρ η Λ where
  toFun φ := (tameCocycleEquiv hℓ T hΦ Λ ρ η).symm
    ⟨φ.toCrossedCocycle, φ.exists_hasExpMonodromy hℓ T hΦ⟩
  invFun D := ⟨D.tameCocycle hℓ T hΦ, D.isCondensedFamily_tameCocycle hℓ T hΦ⟩
  left_inv φ := toCrossedCocycle_injective <| by simp [← coe_tameCocycleEquiv_apply]
  right_inv D := by simp [Equiv.symm_apply_eq, Subtype.ext_iff]

/-- The L-parameter of a Weil–Deligne parameter `D` is the crossed cocycle of `D`. -/
@[simp]
theorem toCrossedCocycle_weilDeligneEquiv_symm (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    ((weilDeligneEquiv hℓ T hΦ Λ ρ η).symm D).toCrossedCocycle = D.tameCocycle hℓ T hΦ :=
  (rfl)

/-- The values of the L-parameter of a Weil–Deligne parameter `D` are those of the crossed cocycle
of `D`. -/
@[simp]
theorem weilDeligneEquiv_symm_apply (D : LocalCrossedWeilDeligneParameter K ρ η Λ)
    (w : WeilGroup K) :
    (weilDeligneEquiv hℓ T hΦ Λ ρ η).symm D w = D.tameCocycle hℓ T hΦ w := by
  rw [← toCrossedCocycle_apply, toCrossedCocycle_weilDeligneEquiv_symm]

/-- The crossed cocycle of the Weil–Deligne parameter of `φ` is `φ`. -/
@[simp]
theorem tameCocycle_weilDeligneEquiv (φ : LParameter ρ η Λ) :
    (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).tameCocycle hℓ T hΦ = φ.toCrossedCocycle := by
  rw [← toCrossedCocycle_weilDeligneEquiv_symm, Equiv.symm_apply_apply]

/-- **The formula for an L-parameter** in terms of its Weil–Deligne parameter `(φ₀, N)`:
`φ w = exp (τ w • N) * φ₀ w`. -/
theorem apply_eq_nilpotentConeExp_mul_cocycle (φ : LParameter ρ η Λ) (w : WeilGroup K) :
    φ w = nilpotentConeExp
        (algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w) •
          (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).monodromy)
        (smul_mem_nilpotentConePoints _ (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).monodromy_mem) *
      (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).cocycle w := by
  rw [← tameCocycle_apply, tameCocycle_weilDeligneEquiv, toCrossedCocycle_apply]

/-- **The cocycle of the Weil–Deligne parameter** `(φ₀, N)` of an L-parameter `φ`:
`φ₀ w = exp (-τ w • N) * φ w`. -/
theorem cocycle_weilDeligneEquiv_apply (φ : LParameter ρ η Λ) (w : WeilGroup K) :
    (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).cocycle w = nilpotentConeExp
        (-algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w) •
          (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).monodromy)
        (smul_mem_nilpotentConePoints _ (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).monodromy_mem) *
      φ w := by
  rw [apply_eq_nilpotentConeExp_mul_cocycle hℓ T hΦ φ w,
    nilpotentConeExp_neg_smul, inv_mul_cancel_left]

/-! ### Gauge and change of coefficients -/

/-- **Equivariance for gauge.** -/
@[simp]
theorem weilDeligneEquiv_smul (g : WithConv (H →ₐ[ℚ_[ℓ]] Λ)) (φ : LParameter ρ η Λ) :
    weilDeligneEquiv hℓ T hΦ Λ ρ η (g • φ) = g • weilDeligneEquiv hℓ T hΦ Λ ρ η φ := by
  rw [← Equiv.eq_symm_apply]
  exact toCrossedCocycle_injective (by simp)

/-- **Naturality in the coefficient algebra.** -/
@[simp]
theorem weilDeligneEquiv_map {Λ' : Type*} [CommRing Λ'] [Algebra ℚ_[ℓ] Λ'] (f : Λ →ₐ[ℚ_[ℓ]] Λ')
    (φ : LParameter ρ η Λ) :
    weilDeligneEquiv hℓ T hΦ Λ' ρ η (φ.map f) =
      (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).mapAlgHom f := by
  rw [← Equiv.eq_symm_apply]
  refine toCrossedCocycle_injective ?_
  simp [tameCocycle_mapAlgHom hℓ T hΦ _ f f.commutes]

/-! ### The monodromy -/

/-- **The characterization of the monodromy.** The monodromy of the Weil–Deligne parameter of `φ` is
the only `N` such that `φ` has exponential monodromy `N`. -/
theorem monodromy_weilDeligneEquiv_eq_iff {φ : LParameter ρ η Λ}
    {N : Λ ⊗[ℚ_[ℓ]] Module.Dual ℚ_[ℓ] (Bialgebra.CotangentSpace ℚ_[ℓ] H)} :
    (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).monodromy = N ↔ φ.toCrossedCocycle.HasExpMonodromy
      (fun w ↦ algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ w)) N := by
  refine ⟨?_, fun h ↦ monodromy_tameCocycleEquiv_symm_mk hℓ T hΦ h⟩
  rintro rfl
  simpa using (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).hasExpMonodromy_tameCocycle hℓ T hΦ

/-- The monodromy of an L-parameter does not depend on the element `Φ` of degree one. -/
theorem monodromy_weilDeligneEquiv_congr {Φ' : WeilGroup K} (hΦ' : weilDegree K Φ' = .ofAdd 1)
    (φ : LParameter ρ η Λ) :
    (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).monodromy =
      (weilDeligneEquiv hℓ T hΦ' Λ ρ η φ).monodromy := by
  rw [monodromy_weilDeligneEquiv_eq_iff,
    CrossedCocycle.hasExpMonodromy_weilTameCoordinate_congr hℓ T hΦ hΦ',
    ← monodromy_weilDeligneEquiv_eq_iff]

/-- **The dependence of the Weil–Deligne parameter on `Φ`**: if `Φ` is replaced by `Φ'`, then the
parameter `(φ₀, N)` of `φ` is replaced by its gauge transform by the point `exp (-b • N)` with
`b = τ' Φ / (1 - q)`, for the tame coordinate `τ'` given by `Φ'` and the order `q` of the residue
field. -/
theorem weilDeligneEquiv_eq_nilpotentConeExp_smul {Φ' : WeilGroup K}
    (hΦ' : weilDegree K Φ' = .ofAdd 1) (φ : LParameter ρ η Λ) :
    weilDeligneEquiv hℓ T hΦ' Λ ρ η φ =
      nilpotentConeExp
          (-algebraMap ℚ_[ℓ] Λ (weilTameCoordinate hℓ T hΦ' Φ / (1 - Nat.card 𝓀[K])) •
            (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).monodromy)
          (smul_mem_nilpotentConePoints _ (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).monodromy_mem) •
        weilDeligneEquiv hℓ T hΦ Λ ρ η φ := by
  rw [← Equiv.eq_symm_apply]
  refine toCrossedCocycle_injective ?_
  rw [toCrossedCocycle_weilDeligneEquiv_symm, tameCocycle_nilpotentConeExp_smul hℓ T hΦ,
    tameCocycle_weilDeligneEquiv]

/-- **The dependence of the monodromy on `T`**: if the isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ` is replaced by
`T'`, then the monodromy for `T` is the multiple by the unit `T' (T⁻¹ 1)` of `ℤ_ℓ` of the one for
`T'`. -/
theorem monodromy_weilDeligneEquiv_eq_smul
    (T' : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (φ : LParameter ρ η Λ) :
    (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).monodromy =
      algebraMap ℚ_[ℓ] Λ (T' (T.symm 1) : ℤ_[ℓ]) •
        (weilDeligneEquiv hℓ T' hΦ Λ ρ η φ).monodromy := by
  rw [monodromy_weilDeligneEquiv_eq_iff,
    ← CrossedCocycle.hasExpMonodromy_weilTameCoordinate_iff_smul hℓ T hΦ T',
    ← monodromy_weilDeligneEquiv_eq_iff]

/-- **The monodromy as a logarithm.** If `σ ∈ I_K` fixes the value `φ σ`, for instance if it
acts trivially on `G(Λ)`, and `φ σ = exp z` for a point `z` of the nilpotent cone, then
`z = t σ • N` for the monodromy `N` of `φ` and the tame coordinate `t` of inertia. -/
theorem eq_smul_monodromy_weilDeligneEquiv (φ : LParameter ρ η Λ) {σ : inertiaSubgroup K}
    (hσ : CommHopfAlgCat.pointsAction ρ Λ (η (inertiaToWeil K σ)) (φ (inertiaToWeil K σ)) =
      φ (inertiaToWeil K σ))
    {z : Λ ⊗[ℚ_[ℓ]] Module.Dual ℚ_[ℓ] (Bialgebra.CotangentSpace ℚ_[ℓ] H)}
    (hz : z ∈ nilpotentConePoints ℚ_[ℓ] H Λ) (h : φ (inertiaToWeil K σ) = nilpotentConeExp z hz) :
    z = algebraMap ℚ_[ℓ] Λ (inertiaTameCoordinate K hℓ T σ).toAdd •
      (weilDeligneEquiv hℓ T hΦ Λ ρ η φ).monodromy :=
  ((monodromy_weilDeligneEquiv_eq_iff hℓ T hΦ).1 rfl).eq_smul_of_apply_eq_nilpotentConeExp hℓ T hΦ
    hσ hz h

include hℓ in
/-- **L-parameters of a commutative group are smooth.** Let `ℓ` be different from the residue
characteristic of `K`, and let `G` be a commutative affine group of finite type over `ℚ_ℓ`, for
example the dual group of a torus. Then an L-parameter with values in `G(Λ)` is trivial on an open
subgroup. -/
theorem exists_openSubgroup_forall_apply_eq_one_of_isCocomm
    [Coalgebra.IsCocomm ℚ_[ℓ] H] (φ : LParameter ρ η Λ) :
    ∃ U : OpenSubgroup (WeilGroup K), ∀ w ∈ U, φ w = 1 := by
  have (n : ℕ) := hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K (hℓ.pow_left n)
  obtain ⟨T⟩ := PadicTateTwist.nonempty_linearEquiv ℓ (AlgebraicClosure K)
  obtain ⟨Φ, hΦ⟩ := exists_isArithFrobeniusLift_weilToAbsolute K
  obtain ⟨N, hN⟩ := φ.exists_hasExpMonodromy hℓ T (weilDegree_eq_ofAdd_one_iff.2 hΦ)
  obtain rfl := hN.eq_zero_of_isCocomm
  exact CrossedCocycle.hasExpMonodromy_zero_iff.1 hN

end LParameter

end TauCeti
