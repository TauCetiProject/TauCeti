/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.TameCoordinate
public import TauCeti.RepresentationTheory.WeilDeligne.Exponential
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.NumberTheory.GaloisRepresentation.GrothendieckMonodromy

/-!
# `ℓ`-adic representations of the Weil group and Weil–Deligne parameters

Let `K` be a nonarchimedean local field with residue field of cardinality `q`, let `ℓ` be a prime
different from the residue characteristic and let `E` be a normed field extension of `ℚ_ℓ`. Let `V`
be a finite-dimensional `E`-vector space. Fix an isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ` and an element `Φ`
of the Weil group `W_K` of degree one, and let `τ : W_K → ℤ_ℓ` be the tame coordinate
(`TauCeti.ClassFieldTheory.weilTameCoordinate`).

**Theorem** (Grothendieck, Deligne). The map

`(r, N) ↦ (w ↦ exp (τ(w) N) r(w))`

is a bijection from the Weil–Deligne parameters of `K` on `V`, where `r` has open kernel, to the
representations of `W_K` on `V` that are continuous for the topology of `E`.

The left side does not use the topology of `E`. The bijection is compatible with linear equivalences
of `V`. Another choice of `T` rescales `N` by a unit of `ℤ_ℓ`, and another choice of `Φ` changes the
parameter by an isomorphism.

## Main definitions

* `TauCeti.LocalWeilDeligneParameter.ellAdicEquiv`: the bijection.

## Main results

* `TauCeti.exists_hasExpMonodromy_weilGroup`: Grothendieck's monodromy theorem for continuous
  representations of the Weil group.
* `TauCeti.exists_hasExpMonodromy_weilGroup_iff`: a representation of the Weil group has exponential
  monodromy exactly when it is continuous.
* `TauCeti.LocalWeilDeligneParameter.ellAdicEquiv_transport`,
  `TauCeti.LocalWeilDeligneParameter.ellAdicEquiv_rescale`: the dependence on `V` and on `T`.
* `TauCeti.LocalWeilDeligneParameter.nonempty_iso_ellAdicEquiv_symm`: the isomorphism class of the
  parameter does not depend on `Φ`.
* `TauCeti.LocalWeilDeligneParameter.N_eq_zero_iff_isOpen_ker`: the monodromy operator is zero
  exactly when the `ℓ`-adic representation has open kernel.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §§8.4.2-8.4.3, p. 569.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.5](https://arxiv.org/abs/2102.13459)
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §4.2.
-/

public section

noncomputable section

namespace TauCeti

open ClassFieldTheory PadicTateTwist _root_.ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
  (T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])
  {Φ : WeilGroup K} (hΦ : weilDegree K Φ = .ofAdd 1)

/-! ### The tame coordinate with values in a coefficient field -/

section Coefficients

variable (E : Type*) [Field E] [Algebra ℚ_[ℓ] E]

/-- The cocycle relation for the tame coordinate with values in an extension `E` of `ℚ_ℓ`. -/
theorem algebraMap_weilTameCoordinate_mul (w w' : WeilGroup K) :
    algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ (w * w')) =
      algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w) +
        (Nat.card 𝓀[K] : E) ^ (weilDegree K w).toAdd *
          algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w') := by
  rw [weilTameCoordinate_mul, PadicInt.coe_add, PadicInt.coe_mul,
    coe_localCyclotomicCharacter_weilToAbsolute hℓ, map_add, map_mul, map_zpow₀, map_natCast]

/-- Each open subgroup of the Weil group has an element of inertia at which the tame coordinate
with values in `E` is not zero. -/
theorem exists_algebraMap_weilTameCoordinate_ne_zero (U : Subgroup (WeilGroup K))
    (hU : IsOpen (U : Set (WeilGroup K))) :
    ∃ w ∈ U, weilDegree K w = 1 ∧ algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w) ≠ 0 := by
  obtain ⟨w, hw, hdeg, h⟩ := exists_weilTameCoordinate_ne_zero hℓ T hΦ hU
  exact ⟨w, hw, hdeg, (map_ne_zero _).2 (PadicInt.coe_ne_zero.2 h)⟩

end Coefficients

/-! ### Grothendieck's theorem for the Weil group -/

variable {E V : Type*} [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Module ℚ V] [TopologicalSpace V] [IsModuleTopology E V]
  {ρ : Representation E (WeilGroup K) V}

/-- **Grothendieck's monodromy theorem for the Weil group.** A representation of the Weil group on a
finite-dimensional vector space over a normed extension of `ℚ_ℓ`, continuous in each vector, has
exponential monodromy for the tame coordinate. -/
theorem exists_hasExpMonodromy_weilGroup (hρ : ∀ v, Continuous (ρ · v)) :
    ∃ N, ρ.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w)) N := by
  have hc := isOpenEmbedding_inertiaToWeil K
  obtain ⟨N, hN⟩ := exists_hasExpMonodromy_of_semiconjBy hℓ T (ρ := ρ.comp (inertiaToWeil K))
    (fun v ↦ (hρ v).comp hc.continuous) (weilDegree_eq_ofAdd_one_iff.1 hΦ) (ρ.toHomUnits Φ)
    fun σ ↦ by
      have h : Φ * inertiaToWeil K σ =
          inertiaToWeil K (MulAut.conjNormal (weilToAbsolute K Φ) σ) * Φ :=
        injective_weilToAbsolute K <| by simp
      simp [SemiconjBy, ← map_mul, h]
  refine ⟨N, (Representation.hasExpMonodromy_comp_iff hc.continuous hc.isOpenMap).1 ?_⟩
  convert hN using 2 with σ
  simp [toAdd_inertiaTameCoordinate]

/-- A representation of the Weil group on a finite-dimensional vector space over a normed extension
of `ℚ_ℓ` has exponential monodromy exactly when it is continuous in each vector. -/
theorem exists_hasExpMonodromy_weilGroup_iff :
    (∃ N, ρ.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w)) N) ↔
      ∀ v, Continuous (ρ · v) :=
  ⟨fun ⟨_, h⟩ ↦ h.continuous_apply <| (continuous_algebraMap ℚ_[ℓ] E).comp <|
    continuous_subtypeVal.comp (continuous_weilTameCoordinate hℓ T hΦ),
    exists_hasExpMonodromy_weilGroup hℓ T hΦ⟩

/-! ### The equivalence -/

namespace LocalWeilDeligneParameter

/-- **Weil–Deligne parameters are the continuous `ℓ`-adic representations of the Weil group**, by
`(r, N) ↦ (w ↦ exp (τ(w) N) r(w))`, where `τ` is the tame coordinate for `T` and `Φ`. -/
def ellAdicEquiv : LocalWeilDeligneParameter K E V ≃
    {ρ : Representation E (WeilGroup K) V // ∀ v, Continuous (ρ · v)} :=
  (WeilDeligneParameter.expRepEquiv (algebraMap_weilTameCoordinate_mul hℓ T hΦ E)
    (exists_algebraMap_weilTameCoordinate_ne_zero hℓ T hΦ E)).trans
    (Equiv.subtypeEquivRight fun _ ↦ exists_hasExpMonodromy_weilGroup_iff hℓ T hΦ)

variable (D : LocalWeilDeligneParameter K E V)

/-- The `ℓ`-adic representation of a parameter is `D.expRep` for the tame coordinate. This gives
access to the comparison of morphisms, `WeilDeligneParameter.homEquivIntertwiningMap`. -/
theorem coe_ellAdicEquiv : (ellAdicEquiv hℓ T hΦ D : Representation E (WeilGroup K) V) =
    D.expRep (τ := fun w ↦ algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w))
      (algebraMap_weilTameCoordinate_mul hℓ T hΦ E) := by
  rw [ellAdicEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    WeilDeligneParameter.coe_expRepEquiv_apply]

/-- The operators of the `ℓ`-adic representation of a parameter. -/
@[simp]
theorem ellAdicEquiv_apply (w : WeilGroup K) :
    (ellAdicEquiv hℓ T hΦ D : Representation E (WeilGroup K) V) w =
      IsNilpotent.exp (algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w) • D.N) * D.r w := by
  rw [coe_ellAdicEquiv, WeilDeligneParameter.expRep_apply]

/-- The `ℓ`-adic representation and the Weil–Deligne parameter agree at `Φ`. -/
theorem ellAdicEquiv_apply_self :
    (ellAdicEquiv hℓ T hΦ D : Representation E (WeilGroup K) V) Φ = D.r Φ := by
  simp

/-- The monodromy operator of the `ℓ`-adic representation of a parameter `(r, N)` is `N`. -/
theorem hasExpMonodromy_ellAdicEquiv :
    (ellAdicEquiv hℓ T hΦ D : Representation E (WeilGroup K) V).HasExpMonodromy
      (fun w ↦ algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w)) D.N := by
  rw [coe_ellAdicEquiv]
  exact D.hasExpMonodromy_expRep _

/-- The parameter of a continuous `ℓ`-adic representation with monodromy `N` is
`(w ↦ exp (-τ(w) N) ρ(w), N)`. -/
theorem ellAdicEquiv_symm_mk {N : Module.End E V} (hρ : ∀ v, Continuous (ρ · v))
    (h : ρ.HasExpMonodromy (fun w ↦ algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ w)) N) :
    (ellAdicEquiv hℓ T hΦ).symm ⟨ρ, hρ⟩ =
      WeilDeligneParameter.ofExpMonodromy (algebraMap_weilTameCoordinate_mul hℓ T hΦ E)
        (exists_algebraMap_weilTameCoordinate_ne_zero hℓ T hΦ E) h :=
  WeilDeligneParameter.expRepEquiv_symm_mk _ _ h

/-- **The monodromy operator is zero exactly when the `ℓ`-adic representation has open kernel**,
that is, when it is also continuous for the discrete topology of `E`. -/
theorem N_eq_zero_iff_isOpen_ker : D.N = 0 ↔
    IsOpen ((ellAdicEquiv hℓ T hΦ D : Representation E (WeilGroup K) V).ker :
      Set (WeilGroup K)) :=
  (hasExpMonodromy_ellAdicEquiv hℓ T hΦ D).eq_zero_iff_isOpen_ker fun U hU ↦
    (exists_algebraMap_weilTameCoordinate_ne_zero hℓ T hΦ E U hU).imp
      fun _ hw ↦ ⟨hw.1, hw.2.2.isUnit⟩

/-- **Compatibility with linear equivalences**: the `ℓ`-adic representation of the transport of a
parameter along `e` is the conjugate by `e`. For `V' = V` this is the equivariance for the action of
`GL(V)` by conjugation. -/
theorem ellAdicEquiv_transport {V' : Type*} [AddCommGroup V'] [Module E V'] [Module ℚ V']
    [TopologicalSpace V'] [IsModuleTopology E V'] [FiniteDimensional E V'] (e : V ≃ₗ[E] V')
    (w : WeilGroup K) :
    (ellAdicEquiv hℓ T hΦ (D.transport e) : Representation E (WeilGroup K) V') w =
      e.conjAlgEquiv E ((ellAdicEquiv hℓ T hΦ D : Representation E (WeilGroup K) V) w) := by
  rw [coe_ellAdicEquiv, coe_ellAdicEquiv, WeilDeligneParameter.expRep_transport]

/-- **The dependence on `T`**: replacing `T` by `T'` has the same effect as multiplying the
monodromy operator by the unit `T' (T⁻¹ 1)` of `ℤ_ℓ`. -/
theorem ellAdicEquiv_rescale
    (T' : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    ellAdicEquiv hℓ T hΦ (D.rescale (algebraMap ℚ_[ℓ] E (T' (T.symm 1) : ℤ_[ℓ]))) =
      ellAdicEquiv hℓ T' hΦ D := by
  refine Subtype.ext ?_
  rw [coe_ellAdicEquiv, coe_ellAdicEquiv]
  exact D.expRep_rescale _ _ fun w ↦ by
    rw [weilTameCoordinate_eq_mul hℓ T hΦ T', PadicInt.coe_mul, map_mul]

/-- **The dependence on `Φ`**: the parameters of a continuous `ℓ`-adic representation for two
elements `Φ` and `Φ'` of degree one are isomorphic. So the isomorphism class of the parameter does
not depend on `Φ`. The isomorphism is `WeilDeligneParameter.isoOfExpMonodromy`. -/
theorem nonempty_iso_ellAdicEquiv_symm {Φ' : WeilGroup K} (hΦ' : weilDegree K Φ' = .ofAdd 1)
    (ρ : {ρ : Representation E (WeilGroup K) V // ∀ v, Continuous (ρ · v)}) :
    Nonempty (WeilDeligneParameter.Iso ((ellAdicEquiv hℓ T hΦ).symm ρ)
      ((ellAdicEquiv hℓ T hΦ').symm ρ)) := by
  obtain ⟨ρ, hρ⟩ := ρ
  obtain ⟨N, h⟩ := exists_hasExpMonodromy_weilGroup hℓ T hΦ hρ
  have hc (w : WeilGroup K) := congrArg (algebraMap ℚ_[ℓ] E)
    (coe_weilTameCoordinate_eq_add hℓ T hΦ hΦ' w)
  simp only [map_add, map_mul, map_sub, map_one, map_zpow₀, map_natCast] at hc
  -- The two coordinates agree on inertia, so `N` is the monodromy operator for both.
  have h' := h.congr (σ := fun w ↦ algebraMap ℚ_[ℓ] E (weilTameCoordinate hℓ T hΦ' w))
    (isOpen_inertia_weil K) fun w hw ↦ by
      rw [← ker_weilDegree, MonoidHom.mem_ker] at hw
      rw [hc w, hw]
      simp
  rw [ellAdicEquiv_symm_mk hℓ T hΦ hρ h, ellAdicEquiv_symm_mk hℓ T hΦ' hρ h']
  exact ⟨WeilDeligneParameter.isoOfExpMonodromy _ _ _ _ h h' hc⟩

end LocalWeilDeligneParameter

end TauCeti
