/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Semidirect
public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
public import TauCeti.RepresentationTheory.WeilDeligne.Crossed
public import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard

/-!
# Weil–Deligne parameters of a local field with values in a dual group

Let `K` be a nonarchimedean local field with residue field of order `q`. Let `G = Spec H` be an
affine group over a field `k` of characteristic zero, for example the dual group of a reductive
group over `K`. Let `W_K` act on `G` through a continuous homomorphism `η : W_K → Q` to a group `Q`
with a topology; for a dual group, `Q` is a finite Galois group. For a `k`-algebra `Λ`, a
**Weil–Deligne parameter** is a pair `(c, N)` of a crossed cocycle `c : W_K → G(Λ)`, which is
trivial on an open subgroup of inertia, and a `Λ`-point `N` of the nilpotent cone of the Lie algebra
`𝔤` of `G`, such that

  `Ad (c w) (w • N) = q ^ (-deg w) • N`

for the geometric degree `deg`, which is `TauCeti.ClassFieldTheory.weilGeometricDegree`. The file
`TauCeti.RepresentationTheory.WeilDeligne.Crossed` defines such pairs for an arbitrary
representation, cone and character. Here these data are the actual ones: the adjoint representation
of `G(Λ) ⋊ Q` on `Λ ⊗ 𝔤`, the points of the scheme-theoretic nilpotent cone and the Tate character
`w ↦ q ^ (-deg w)` of `W_K`. So the hypotheses of the general constructions hold. If `Q` is
discrete, then `G(Λ)` acts on the parameters by gauge, `h • (c, N) = (h • c, Ad h N)`.

The order `q` is a unit of every `k`-algebra, so the Tate character is written here as the
unramified homomorphism `TauCeti.GaloisRep.weilUnramifiedHom` of the unit
`TauCeti.residueCardUnit`, with no hypothesis on `q`. By
`TauCeti.ClassFieldTheory.weilTateCharacter_eq_weilUnramifiedHom_residueCardUnit` it is equal to
`TauCeti.ClassFieldTheory.weilTateCharacter`.

## The cone condition is automatic

If `Q` is finite, a pair that satisfies the eigenvalue equation has `N` in the nilpotent cone
(`TauCeti.LocalCrossedWeilDeligneParameter.mem_nilpotentConePoints_of_forall_apply_eq_smul`).
A power `Frob ^ m` of an arithmetic Frobenius element acts trivially on `G`, because `Q` is finite.
So the point `c (Frob ^ m)` of `G` scales `N` by `q ^ m`. An invariant polynomial `f`, homogeneous
of degree `d > 0`, then satisfies `f(N) = q ^ (m * d) * f(N)`, and `q ^ (m * d) - 1` is invertible
in `Λ`. The conclusion is about the scheme-theoretic cone, and `Λ` can have nilpotent elements. For
a commutative group, such as the dual group of a torus, it says that `N = 0`
(`TauCeti.LocalCrossedWeilDeligneParameter.monodromy_eq_zero_of_isCocomm`).

## Main definitions

* `TauCeti.LocalCrossedWeilDeligneParameter`: the Weil–Deligne parameters of `K` for `G ⋊ Q`.
* `TauCeti.LocalCrossedWeilDeligneParameter.instMulAction`: the gauge action of `G(Λ)`.
* `TauCeti.LocalCrossedWeilDeligneParameter.ofCocycle`: the parameter with monodromy zero.
* `TauCeti.LocalCrossedWeilDeligneParameter.mapAlgHom`: change of coefficients.
* `TauCeti.LocalCrossedWeilDeligneParameter.congrAction`: the parameters depend only on the action
  of `W_K` on `G`, and not on the group `Q` through which it factors.
* `TauCeti.LocalCrossedWeilDeligneParameter.equivCocycleMonodromy`: the parameters are the pairs
  `(c, N)` that satisfy the eigenvalue equation, with no condition on the cone.

## Main results

* `TauCeti.LocalCrossedWeilDeligneParameter.mem_nilpotentConePoints_of_forall_apply_eq_smul`: the
  eigenvalue equation implies that `N` lies on the nilpotent cone.
* `TauCeti.LocalCrossedWeilDeligneParameter.monodromy_eq_zero_of_isCocomm`: for a commutative group
  `N = 0`.
* `TauCeti.LocalCrossedWeilDeligneParameter.exists_smul_eq_iff_of_forall_smul`: gauge equivalence of
  parameters in terms of their cocycles, if a cocycle has only one completion up to gauge.
* `TauCeti.LocalCrossedWeilDeligneParameter.smul_ofCocycle`,
  `TauCeti.LocalCrossedWeilDeligneParameter.mapAlgHom_ofCocycle` and
  `TauCeti.LocalCrossedWeilDeligneParameter.mapAlgHom_smul`: gauge, change of coefficients and the
  parameters with monodromy zero are compatible.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4, Proposition VIII.2.5 and Proposition
  VIII.2.11](https://arxiv.org/abs/2102.13459)
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1.
-/

public section

noncomputable section

open CategoryTheory
open _root_.ValuativeRel
open scoped TensorProduct

namespace TauCeti

open ClassFieldTheory GaloisRep _root_.TauCeti.CommHopfAlgCat

universe u

section ResidueCard

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (k : Type*) [Field k] [CharZero k]

/-- For the field `k` itself, the Tate character is `TauCeti.WeilDeligneParameter.omega`, the
character `w ↦ q ^ weilDegree K w` for the arithmetic degree, which occurs in the definition of the
special representations. -/
theorem weilUnramifiedHom_residueCardUnit_eq_omega :
    weilUnramifiedHom K (residueCardUnit K k k) =
      WeilDeligneParameter.omega (weilDegree K) (natCard_residueField_ne_zero K) := by
  ext w
  simp [Units.val_zpow_eq_zpow_val]

end ResidueCard

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {Q : Type*} [Group Q] [TopologicalSpace Q]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- A **Weil–Deligne parameter** of the local field `K` with values in the affine group `Spec H`
over a field `k` of characteristic zero, on which the Weil group acts through `η : W_K → Q` and the
action `ρ` of `Q`. Over a `k`-algebra `Λ`, it is a crossed cocycle `c` of `W_K` in the `Λ`-points,
which is trivial on an open subgroup, and a `Λ`-point `N` of the nilpotent cone such that
`Ad (c w) (w • N) = q ^ (-deg w) • N` for the geometric degree of `W_K`. -/
abbrev LocalCrossedWeilDeligneParameter (ρ : Q →* Aut H) (η : WeilGroup K →ₜ* Q) (Λ : Type*)
    [CommRing Λ] [Algebra k Λ] :=
  CrossedWeilDeligneParameter (pointsAction ρ Λ) η (semidirectAdjoint ρ Λ)
    (nilpotentConePoints k H Λ) (weilUnramifiedHom K (residueCardUnit K k Λ))

namespace LocalCrossedWeilDeligneParameter

variable {K} {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q} {Λ : Type*} [CommRing Λ] [Algebra k Λ]

/-! ### The conditions on a parameter -/

/-- The cocycle of a parameter is trivial on an open subgroup of inertia. -/
theorem exists_openSubgroup_inertia (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    ∃ U : OpenSubgroup (inertiaSubgroup K), ∀ σ ∈ U, D.cocycle (inertiaToWeil K σ) = 1 :=
  (exists_openSubgroup_forall_iff_inertia K).mp D.exists_openSubgroup

/-- The equation of a Weil–Deligne parameter, with its action written out:
`Ad (c w) (w • N) = q ^ (-deg w) • N` for the geometric degree. -/
theorem endOfPoint_monodromy (D : LocalCrossedWeilDeligneParameter K ρ η Λ) (w : WeilGroup K) :
    letI := Derivation.adjointComodule (R := k) (H := H)
    Comodule.endOfPoint 𝔤 (D.cocycle w).ofConv
        ((tangentAction ρ (η w)).baseChange Λ D.monodromy) =
      ((residueCardUnit K k Λ ^ (-(weilGeometricDegree K w).toAdd) : Λˣ) : Λ) • D.monodromy := by
  simp only [← weilUnramifiedHom_apply_eq_zpow_neg, ← D.apply_monodromy w, semidirectAdjoint_apply,
    CrossedCocycle.left_toSemidirectHom, CrossedCocycle.right_toSemidirectHom,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]

/-- **The cone condition is automatic.** Let `Q` be finite, let `c` be a crossed cocycle of the
Weil group and let `N` be a vector of `Λ ⊗ 𝔤` with `Ad (c w) (w • N) = q ^ (-deg w) • N` for all
`w`. Then `N` lies on the scheme-theoretic nilpotent cone. -/
theorem mem_nilpotentConePoints_of_forall_apply_eq_smul [Finite Q]
    (c : CrossedCocycle ((pointsAction ρ Λ).comp η.toMonoidHom)) {N : Λ ⊗[k] 𝔤}
    (hN : ∀ w, semidirectAdjoint ρ Λ (c.toSemidirectHom w) N =
      (weilUnramifiedHom K (residueCardUnit K k Λ) w : Λ) • N) :
    N ∈ nilpotentConePoints k H Λ := by
  obtain ⟨w, hw⟩ := exists_isArithFrobeniusLift_weilToAbsolute K
  -- A power of Frobenius acts trivially on the group, so it acts on `N` through a `Λ`-point.
  have hm : 0 < orderOf (η w) := orderOf_pos _
  have hx : c.toSemidirectHom (w ^ orderOf (η w)) =
      SemidirectProduct.inl (c (w ^ orderOf (η w))) := by
    refine SemidirectProduct.ext (CrossedCocycle.left_toSemidirectHom c _) ?_
    rw [CrossedCocycle.right_toSemidirectHom, SemidirectProduct.right_inl, map_pow,
      ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass, pow_orderOf_eq_one]
  have h := hN (w ^ orderOf (η w))
  rw [hx, semidirectAdjoint_inl, map_pow (weilUnramifiedHom K _),
    weilUnramifiedHom_apply_of_isArithFrobeniusLift _ hw, Units.val_pow_eq_pow_val] at h
  refine mem_nilpotentConePoints_of_endOfPoint_eq_smul h fun n hn ↦ ?_
  rw [← pow_mul]
  exact (isUnit_residueCardUnit_pow_sub_one K k Λ (Nat.mul_pos hm hn)).isRegular.left

variable (ρ η Λ) in
/-- **Parameters as solutions of the eigenvalue equation.** If `Q` is finite, a Weil–Deligne
parameter is the same as a crossed cocycle `c`, trivial on an open subgroup of inertia, and a vector
`N` of `Λ ⊗ 𝔤` such that `Ad (c w) (w • N) = q ^ (-deg w) • N` for all `w`. In particular the
cocycle and the monodromy determine the parameter. -/
-- The coercion of `η` is the simp normal form of `η.toMonoidHom`; the simp lemmas below need it.
def equivCocycleMonodromy [Finite Q] : LocalCrossedWeilDeligneParameter K ρ η Λ ≃
    {p : CrossedCocycle ((pointsAction ρ Λ).comp (η : WeilGroup K →* Q)) × (Λ ⊗[k] 𝔤) //
      (∃ U : OpenSubgroup (inertiaSubgroup K), ∀ σ ∈ U, p.1 (inertiaToWeil K σ) = 1) ∧
        ∀ w, semidirectAdjoint ρ Λ (p.1.toSemidirectHom w) p.2 =
          (weilUnramifiedHom K (residueCardUnit K k Λ) w : Λ) • p.2} where
  toFun D := ⟨(D.cocycle, D.monodromy), D.exists_openSubgroup_inertia, D.apply_monodromy⟩
  invFun p :=
    { cocycle := p.val.1
      exists_openSubgroup := (exists_openSubgroup_forall_iff_inertia K).mpr p.property.1
      monodromy := p.val.2
      monodromy_mem := mem_nilpotentConePoints_of_forall_apply_eq_smul p.val.1 p.property.2
      apply_monodromy := p.property.2 }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivCocycleMonodromy_apply [Finite Q] (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    (equivCocycleMonodromy ρ η Λ D : _ × _) = (D.cocycle, D.monodromy) :=
  (rfl)

@[simp]
theorem cocycle_equivCocycleMonodromy_symm [Finite Q] (p) :
    ((equivCocycleMonodromy (K := K) ρ η Λ).symm p).cocycle = p.val.1 :=
  (rfl)

@[simp]
theorem monodromy_equivCocycleMonodromy_symm [Finite Q] (p) :
    ((equivCocycleMonodromy (K := K) ρ η Λ).symm p).monodromy = p.val.2 :=
  (rfl)

/-- **Parameters of a commutative group have monodromy zero**, for example those of the dual group
of a torus. The ring `Λ` can have nilpotent elements. -/
@[simp]
theorem monodromy_eq_zero_of_isCocomm [Coalgebra.IsCocomm k H]
    (D : LocalCrossedWeilDeligneParameter K ρ η Λ) : D.monodromy = 0 := by
  simpa [nilpotentConePoints_eq_singleton_zero_of_isCocomm] using D.monodromy_mem

/-! ### The gauge action -/

section Gauge

variable [DiscreteTopology Q]

/-- **The gauge action** of the `Λ`-points of the group on Weil–Deligne parameters:
`h • (c, N) = (h • c, Ad h N)`. -/
instance instMulAction : MulAction (WithConv (H →ₐ[k] Λ))
    (LocalCrossedWeilDeligneParameter K ρ η Λ) where
  smul h D :=
    D.gauge (fun h ↦ mapsTo_semidirectAdjoint_nilpotentConePoints ρ (SemidirectProduct.inl h)) h
  one_smul := CrossedWeilDeligneParameter.gauge_one _
  mul_smul := CrossedWeilDeligneParameter.gauge_mul _

theorem smul_eq_gauge (h : WithConv (H →ₐ[k] Λ)) (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    h • D = D.gauge
      (fun h ↦ mapsTo_semidirectAdjoint_nilpotentConePoints ρ (SemidirectProduct.inl h)) h :=
  (rfl)

@[simp]
theorem cocycle_smul (h : WithConv (H →ₐ[k] Λ)) (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    (h • D).cocycle = h • D.cocycle :=
  CrossedWeilDeligneParameter.cocycle_gauge _ h D

@[simp]
theorem monodromy_smul (h : WithConv (H →ₐ[k] Λ)) (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    letI := Derivation.adjointComodule (R := k) (H := H)
    (h • D).monodromy = Comodule.endOfPoint 𝔤 h.ofConv D.monodromy := by
  rw [smul_eq_gauge, CrossedWeilDeligneParameter.monodromy_gauge, semidirectAdjoint_inl]

/-- Suppose that every gauge transform of `D` with the same cocycle as `D'` is gauge equivalent to
`D'`. Then `D` and `D'` are gauge equivalent exactly when their cocycles are. -/
theorem exists_smul_eq_iff_of_forall_smul {D D' : LocalCrossedWeilDeligneParameter K ρ η Λ}
    (h : ∀ g : WithConv (H →ₐ[k] Λ), D'.cocycle = (g • D).cocycle →
      ∃ g' : WithConv (H →ₐ[k] Λ), g' • g • D = D') :
    (∃ g : WithConv (H →ₐ[k] Λ), g • D = D') ↔
      ∃ g : WithConv (H →ₐ[k] Λ), g • D.cocycle = D'.cocycle := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, by rw [← hg, cocycle_smul]⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨g', hg'⟩ := h g (by rw [cocycle_smul, hg])
  exact ⟨g' * g, by rw [mul_smul, hg']⟩

end Gauge

/-! ### Monodromy zero -/

section OfCocycle

variable (c : CrossedCocycle ((pointsAction ρ Λ).comp η.toMonoidHom))
  (hc : ∃ U : OpenSubgroup (inertiaSubgroup K), ∀ σ ∈ U, c (inertiaToWeil K σ) = 1)

/-- The Weil–Deligne parameter with monodromy zero of a crossed cocycle that is trivial on an open
subgroup of inertia. In particular an unramified cocycle, which is trivial on inertia, defines a
parameter. -/
def ofCocycle : LocalCrossedWeilDeligneParameter K ρ η Λ :=
  CrossedWeilDeligneParameter.ofCocycle _ _ (zero_mem_nilpotentConePoints k H Λ) c
    ((exists_openSubgroup_forall_iff_inertia K).mpr hc)

@[simp]
theorem cocycle_ofCocycle : (ofCocycle c hc).cocycle = c :=
  CrossedWeilDeligneParameter.cocycle_ofCocycle _ _ _ c _

@[simp]
theorem monodromy_ofCocycle : (ofCocycle c hc).monodromy = 0 :=
  CrossedWeilDeligneParameter.monodromy_ofCocycle _ _ _ c _

/-- A parameter comes from its cocycle exactly when its monodromy is zero. -/
@[simp]
theorem ofCocycle_cocycle_eq_iff (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    ofCocycle D.cocycle D.exists_openSubgroup_inertia = D ↔ D.monodromy = 0 :=
  CrossedWeilDeligneParameter.ofCocycle_cocycle_eq_iff _ _ _ D

/-- Gauge sends the parameter with monodromy zero of `c` to the one of `h • c`. -/
@[simp]
theorem smul_ofCocycle [DiscreteTopology Q] (h : WithConv (H →ₐ[k] Λ)) :
    h • ofCocycle c hc = ofCocycle (h • c)
      ((exists_openSubgroup_forall_iff_inertia K).mp <| CrossedCocycle.exists_openSubgroup_smul h <|
        (exists_openSubgroup_forall_iff_inertia K).mpr hc) :=
  CrossedWeilDeligneParameter.gauge_ofCocycle _ _ _ _ h c _

end OfCocycle

/-! ### Change of coefficients -/

section Map

variable {Λ' Λ'' : Type*} [CommRing Λ'] [Algebra k Λ'] [CommRing Λ''] [Algebra k Λ'']

/-- **Change of coefficients** along an algebra homomorphism `f : Λ → Λ'`: compose the cocycle
with `f` and take the image of the monodromy in `Λ' ⊗ 𝔤`. -/
def mapAlgHom (f : Λ →ₐ[k] Λ') (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    LocalCrossedWeilDeligneParameter K ρ η Λ' :=
  D.map (AlgHom.mapValue f) (fun q x ↦ mapValue_pointsAction ρ f q x)
    ((LinearMap.id : 𝔤 →ₗ[k] 𝔤).baseChangeₛₗ (τ := f.toRingHom) f.commutes)
    (fun x N ↦ by
      simpa only [LinearMap.coe_baseChangeₛₗ_id] using f.rTensor_semidirectAdjoint ρ x N)
    (fun N hN ↦ by
      simpa only [LinearMap.coe_baseChangeₛₗ_id] using f.rTensor_mem_nilpotentConePoints hN)
    (fun w ↦ by
      rw [← map_residueCardUnit K k f, ← comp_weilUnramifiedHom,
        MonoidHom.comp_apply, Units.coe_map]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidHom.coe_ofClass])

@[simp]
theorem cocycle_mapAlgHom (f : Λ →ₐ[k] Λ') (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    (D.mapAlgHom f).cocycle =
      D.cocycle.map (AlgHom.mapValue f) fun w ↦ mapValue_pointsAction ρ f (η w) :=
  CrossedWeilDeligneParameter.cocycle_map _ _ _ _ _ _ D

@[simp]
theorem monodromy_mapAlgHom (f : Λ →ₐ[k] Λ') (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    (D.mapAlgHom f).monodromy = f.toLinearMap.rTensor 𝔤 D.monodromy :=
  (CrossedWeilDeligneParameter.monodromy_map _ _ _ _ _ _ D).trans
    (congrFun (LinearMap.coe_baseChangeₛₗ_id f) D.monodromy)

@[simp]
theorem mapAlgHom_id (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    D.mapAlgHom (AlgHom.id k Λ) = D := by
  ext <;> simp

@[simp]
theorem mapAlgHom_mapAlgHom (f : Λ →ₐ[k] Λ') (g : Λ' →ₐ[k] Λ'')
    (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    (D.mapAlgHom f).mapAlgHom g = D.mapAlgHom (g.comp f) := by
  ext <;> simp [LinearMap.rTensor_comp_apply]

/-- Change of coefficients commutes with gauge. -/
@[simp]
theorem mapAlgHom_smul [DiscreteTopology Q] (f : Λ →ₐ[k] Λ') (h : WithConv (H →ₐ[k] Λ))
    (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    (h • D).mapAlgHom f = AlgHom.mapValue f h • D.mapAlgHom f :=
  CrossedWeilDeligneParameter.map_gauge _ _ _ _ _ _ _ _ h D

/-- Change of coefficients preserves parameters with monodromy zero. -/
@[simp]
theorem mapAlgHom_ofCocycle (f : Λ →ₐ[k] Λ')
    (c : CrossedCocycle ((pointsAction ρ Λ).comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup (inertiaSubgroup K), ∀ σ ∈ U, c (inertiaToWeil K σ) = 1) :
    (ofCocycle c hc).mapAlgHom f =
      ofCocycle (c.map (AlgHom.mapValue f) fun w ↦ mapValue_pointsAction ρ f (η w))
        (hc.imp fun _ hU σ hσ ↦ by rw [CrossedCocycle.map_apply, hU σ hσ, map_one]) := by
  ext <;> simp

end Map

/-! ### Change of the acting group -/

section CongrAction

variable {Q' : Type*} [Group Q'] [TopologicalSpace Q'] {ρ' : Q' →* Aut H} {η' : WeilGroup K →ₜ* Q'}

/-- The underlying map of `TauCeti.LocalCrossedWeilDeligneParameter.congrAction`. -/
private def congrActionAux (h : ∀ w, ρ' (η' w) = ρ (η w))
    (D : LocalCrossedWeilDeligneParameter K ρ η Λ) :
    LocalCrossedWeilDeligneParameter K ρ' η' Λ where
  cocycle := D.cocycle.comapOfEq (MonoidHom.id _) <|
    MonoidHom.ext fun w ↦ (pointsAction_congr (h w) Λ).symm
  exists_openSubgroup := by simpa using D.exists_openSubgroup
  monodromy := D.monodromy
  monodromy_mem := D.monodromy_mem
  apply_monodromy w := by
    rw [← D.apply_monodromy w]
    exact DFunLike.congr_fun (semidirectAdjoint_congr (by simp) (by simpa using h w)) _

/-- **Change of the acting group.** If `W_K` acts on `Spec H` in the same way through `η : W_K → Q`
and through `η' : W_K → Q'`, then the parameters for the two actions correspond, with the same
cocycle and the same monodromy. For example `Q'` can be a larger finite quotient of `W_K`. -/
def congrAction (h : ∀ w, ρ' (η' w) = ρ (η w)) :
    LocalCrossedWeilDeligneParameter K ρ η Λ ≃ LocalCrossedWeilDeligneParameter K ρ' η' Λ where
  toFun := congrActionAux h
  invFun := congrActionAux fun w ↦ (h w).symm
  left_inv D := by ext <;> simp [congrActionAux]
  right_inv D := by ext <;> simp [congrActionAux]

variable (h : ∀ w, ρ' (η' w) = ρ (η w)) (D : LocalCrossedWeilDeligneParameter K ρ η Λ)

/-- The cocycle of `congrAction h D` is that of `D`, for the equal action of `W_K`. -/
@[simp]
theorem cocycle_congrAction : (congrAction h D).cocycle =
    D.cocycle.comapOfEq (MonoidHom.id _)
      (MonoidHom.ext fun w ↦ (pointsAction_congr (h w) Λ).symm) :=
  (rfl)

/-- The cocycle of `congrAction h D` has the same values as that of `D`. -/
theorem cocycle_congrAction_apply (w : WeilGroup K) :
    (congrAction h D).cocycle w = D.cocycle w :=
  CrossedCocycle.comapOfEq_apply _ _ _ w

/-- The monodromy of `congrAction h D` is that of `D`. -/
@[simp]
theorem monodromy_congrAction : (congrAction h D).monodromy = D.monodromy :=
  (rfl)

/-- The inverse of a change of the acting group is the change in the other direction. -/
@[simp]
theorem congrAction_symm :
    (congrAction (Λ := Λ) h).symm = congrAction fun w ↦ (h w).symm :=
  (rfl)

/-- For a single action, change of the acting group does nothing. -/
@[simp]
theorem congrAction_self (h : ∀ w, ρ (η w) = ρ (η w)) : congrAction h D = D := by
  ext <;> simp

/-- Successive changes of the acting group are one change. -/
@[simp]
theorem congrAction_congrAction {Q'' : Type*} [Group Q''] [TopologicalSpace Q'']
    {ρ'' : Q'' →* Aut H} {η'' : WeilGroup K →ₜ* Q''} (h' : ∀ w, ρ'' (η'' w) = ρ' (η' w)) :
    congrAction h' (congrAction h D) = congrAction (fun w ↦ (h' w).trans (h w)) D := by
  ext <;> simp

/-- Change of the acting group commutes with gauge. -/
@[simp]
theorem congrAction_smul [DiscreteTopology Q] [DiscreteTopology Q'] (g : WithConv (H →ₐ[k] Λ)) :
    congrAction h (g • D) = g • congrAction h D := by
  refine CrossedWeilDeligneParameter.ext ?_ (by simp)
  rw [cocycle_congrAction, cocycle_smul, cocycle_smul, cocycle_congrAction]
  exact CrossedCocycle.comapOfEq_smul _ _ _ g

/-- Change of the acting group commutes with change of coefficients. -/
@[simp]
theorem mapAlgHom_congrAction {Λ' : Type*} [CommRing Λ'] [Algebra k Λ'] (f : Λ →ₐ[k] Λ') :
    (congrAction h D).mapAlgHom f = congrAction h (D.mapAlgHom f) := by
  ext <;> simp

/-- Change of the acting group preserves parameters with monodromy zero. -/
@[simp]
theorem congrAction_ofCocycle (c : CrossedCocycle ((pointsAction ρ Λ).comp η.toMonoidHom))
    (hc : ∃ U : OpenSubgroup (inertiaSubgroup K), ∀ σ ∈ U, c (inertiaToWeil K σ) = 1) :
    congrAction h (ofCocycle c hc) =
      ofCocycle (c.comapOfEq (MonoidHom.id _)
        (MonoidHom.ext fun w ↦ (pointsAction_congr (h w) Λ).symm)) (by simpa using hc) := by
  ext <;> simp

end CongrAction

end LocalCrossedWeilDeligneParameter

end TauCeti
