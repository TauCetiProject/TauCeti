/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Rescale
public import TauCeti.RepresentationTheory.Exp.Monodromy
import TauCeti.LinearAlgebra.End.Log
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Exp.Twist

/-!
# Weil–Deligne parameters and representations with exponential inertia action

Let `W` be the Weil group of a nonarchimedean local field, with its arithmetic degree `deg`, and let
`q` be the cardinality of the residue field. Fix a map `τ : W → E` with
`τ (w * w') = τ w + q ^ deg w * τ w'`. The intended example is the extension of the `ℓ`-adic tame
character of inertia that vanishes on a chosen Frobenius element `Φ`.

A Weil–Deligne parameter `(V, r, N)` gives the representation `ρ w = exp (τ w • N) * r w` of `W`.
It has exponential monodromy `N` (`Representation.HasExpMonodromy`): on an open subgroup,
`ρ w = exp (τ w • N)`. Assume that each
open subgroup of `W` contains an element `w` of degree zero with `τ w ≠ 0`. Then this file proves
that each representation with exponential monodromy comes from a unique Weil–Deligne parameter. The
relation `ρ w * N = q ^ deg w • N * ρ w` is a consequence and not a hypothesis. A linear map
intertwines two representations exactly when it is a morphism of the parameters; for this it is
enough that `τ` is nonzero on each open subgroup.

Let `ℓ` be different from the residue characteristic, and let `τ` be the tame example above. By
Grothendieck's `ℓ`-adic monodromy theorem, each finite-dimensional continuous `ℓ`-adic
representation of `W` has exponential monodromy. This file does not use that theorem. The resulting
equivalence is `TauCeti.LocalWeilDeligneParameter.ellAdicEquiv`.

## Main definitions

* `TauCeti.WeilDeligneParameter.expRep`: the representation `w ↦ exp (τ w • N) * r w`.
* `TauCeti.WeilDeligneParameter.ofExpMonodromy`: the parameter of a representation.
* `TauCeti.WeilDeligneParameter.expRepEquiv`: the resulting bijection.
* `TauCeti.WeilDeligneParameter.homEquivIntertwiningMap`: the additive bijection on morphisms.
* `TauCeti.WeilDeligneParameter.isoOfExpMonodromy`: cohomologous cocycles `τ` give isomorphic
  parameters.

## Main results

* `TauCeti.WeilDeligneParameter.intertwines_expRep_iff`: comparison of morphisms.
* `TauCeti.WeilDeligneParameter.expRep_transport`: compatibility with linear equivalences.
* `TauCeti.WeilDeligneParameter.expRep_rescale`: a multiple of `τ` rescales the monodromy.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §§8.4.2–8.4.3, p. 569.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.5](https://arxiv.org/abs/2102.13459)
-/

public section

namespace TauCeti.WeilDeligneParameter

open IsNilpotent

variable {E W V V' : Type*} [Field E] [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module E V] [Module ℚ V] [AddCommGroup V'] [Module E V'] [Module ℚ V']
  {deg : W →* Multiplicative ℤ} {q : ℕ}

/-! ### The representation of a parameter -/

variable {τ : W → E} (hτ : ∀ w w', τ (w * w') = τ w + (q : E) ^ (deg w).toAdd * τ w')

/-- The representation `w ↦ exp (τ w • N) * r w` of a Weil–Deligne parameter `(V, r, N)`. -/
noncomputable def expRep (D : WeilDeligneParameter E W V deg q) : Representation E W V :=
  .expTwist (χ := fun w ↦ (q : E) ^ (deg w).toAdd) D.isNilpotent_N
    (fun w ↦ (D.r_mul_N w).trans (smul_mul_assoc _ _ _).symm) hτ

@[simp]
theorem expRep_apply (D : WeilDeligneParameter E W V deg q) (w : W) :
    D.expRep hτ w = exp (τ w • D.N) * D.r w := by
  rw [expRep, Representation.expTwist_apply]

/-- The representation of a parameter `(V, r, N)` has exponential monodromy `N`. -/
theorem hasExpMonodromy_expRep (D : WeilDeligneParameter E W V deg q) :
    (D.expRep hτ).HasExpMonodromy τ D.N :=
  ⟨D.isNilpotent_N, D.r.ker, D.isOpen_ker, fun w hw ↦ by
    rw [expRep_apply, MonoidHom.mem_ker.mp hw, mul_one]⟩

/-- The Weil action conjugates `exp (a • N)` to `exp ((q ^ deg w * a) • N)`. -/
theorem r_mul_exp_smul_N (D : WeilDeligneParameter E W V deg q) (a : E) (w : W) :
    D.r w * exp (a • D.N) = exp (((q : E) ^ (deg w).toAdd * a) • D.N) * D.r w := by
  refine (Module.End.commute_exp_left_of_commute (D.isNilpotent_N.smul _)
    (D.isNilpotent_N.smul _) ?_).symm
  rw [LinearMap.comp_smul, ← Module.End.mul_eq_comp (D.r w), D.r_mul_N, LinearMap.smul_comp,
    smul_smul, mul_comm, Module.End.mul_eq_comp]

/-- The representation of the transport of a parameter along `e` is the conjugate by `e`. -/
theorem expRep_transport (D : WeilDeligneParameter E W V deg q) (e : V ≃ₗ[E] V') (w : W) :
    (D.transport e).expRep hτ w = e.conjAlgEquiv E (D.expRep hτ w) := by
  refine LinearMap.ext fun v ↦ ?_
  have h : e.toLinearMap ∘ₗ exp (τ w • D.N) = exp (τ w • (D.transport e).N) ∘ₗ e.toLinearMap :=
    (Module.End.comp_exp_eq_exp_comp_iff (D.isNilpotent_N.smul _)
      ((D.transport e).isNilpotent_N.smul _)).2 (by ext; simp)
  simpa [LinearEquiv.conjAlgEquiv_apply] using (LinearMap.congr_fun h (D.r w (e.symm v))).symm

/-- Multiplying the cocycle `τ` by a scalar `a` is the same as rescaling the monodromy by `a`. -/
theorem expRep_rescale (D : WeilDeligneParameter E W V deg q) {τ' : W → E}
    (hτ' : ∀ w w', τ' (w * w') = τ' w + (q : E) ^ (deg w).toAdd * τ' w') {a : E}
    (h : ∀ w, τ' w = a * τ w) : (D.rescale a).expRep hτ = D.expRep hτ' :=
  MonoidHom.ext fun w ↦ by
    rw [expRep_apply, expRep_apply, rescale_r, rescale_N, smul_smul, h, mul_comm]

/-! ### The parameter of a representation -/

variable (hτ0 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, deg w = 1 ∧ τ w ≠ 0)
  [SeparatelyContinuousMul W]

/-- The Weil–Deligne parameter `w ↦ exp (-τ w • N) * ρ w` of a representation `ρ` with exponential
monodromy `N`. -/
noncomputable def ofExpMonodromy {ρ : Representation E W V} {N : Module.End E V}
    (h : ρ.HasExpMonodromy τ N) : WeilDeligneParameter E W V deg q :=
  let r : Representation E W V := .expTwist (σ := fun w ↦ -τ w) h.isNilpotent
    (h.mul_eq_smul_mul hτ hτ0) fun w w' ↦ by rw [hτ, neg_add, mul_neg]
  { r := r
    isOpen_ker := by
      obtain ⟨U, hU, hρ⟩ := h.exists_isOpen
      refine Subgroup.isOpen_mono (H₁ := U) (fun w hw ↦ MonoidHom.mem_ker.mpr ?_) hU
      rw [Representation.expTwist_apply, hρ w hw, neg_smul,
        exp_neg_mul_exp_self (h.isNilpotent.smul _)]
    N := N
    isNilpotent_N := h.isNilpotent
    conj_N := fun w ↦ by
      have h1 : N * exp (-τ w • N) = exp (-τ w • N) * N :=
        (Module.End.commute_exp_left_of_commute (g := N) (h.isNilpotent.smul _)
          (h.isNilpotent.smul _) (by rw [LinearMap.comp_smul, LinearMap.smul_comp])).symm
      have h2 : exp (-τ w • N) * ρ w * N =
          (q : E) ^ (deg w).toAdd • (N * (exp (-τ w • N) * ρ w)) := by
        rw [mul_assoc, h.mul_eq_smul_mul hτ hτ0 w, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
          ← mul_assoc, h1]
      have hr : r w = exp (-τ w • N) * ρ w := Representation.expTwist_apply _ _ _ w
      exact Representation.mul_mul_inv_eq_smul_of_mul_eq_smul_mul (ρ := r) (by rwa [hr]) }

@[simp]
theorem ofExpMonodromy_r_apply {ρ : Representation E W V} {N : Module.End E V}
    (h : ρ.HasExpMonodromy τ N) (w : W) :
    (ofExpMonodromy hτ hτ0 h).r w = exp (-τ w • N) * ρ w := by
  rw [ofExpMonodromy, Representation.expTwist_apply]

@[simp]
theorem ofExpMonodromy_N {ρ : Representation E W V} {N : Module.End E V}
    (h : ρ.HasExpMonodromy τ N) : (ofExpMonodromy hτ hτ0 h).N = N :=
  (rfl)

/-- The representation of the parameter of `ρ` is `ρ`. -/
@[simp]
theorem expRep_ofExpMonodromy {ρ : Representation E W V} {N : Module.End E V}
    (h : ρ.HasExpMonodromy τ N) : (ofExpMonodromy hτ hτ0 h).expRep hτ = ρ := by
  refine MonoidHom.ext fun w ↦ ?_
  rw [expRep_apply, ofExpMonodromy_N, ofExpMonodromy_r_apply, ← mul_assoc, neg_smul,
    exp_mul_exp_neg_self (h.isNilpotent.smul _), one_mul]

/-- The parameter of the representation of `D` is `D`, for each witness `h` of the exponential
monodromy. -/
@[simp]
theorem ofExpMonodromy_expRep (D : WeilDeligneParameter E W V deg q) {N : Module.End E V}
    (h : (D.expRep hτ).HasExpMonodromy τ N) : ofExpMonodromy hτ hτ0 h = D := by
  have hN : N = D.N := h.unique (D.hasExpMonodromy_expRep hτ)
    fun U hU ↦ (hτ0 U hU).imp fun _ hw ↦ ⟨hw.1, hw.2.2.isUnit⟩
  subst hN
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (ofExpMonodromy_N hτ hτ0 _)
  rw [ofExpMonodromy_r_apply, expRep_apply, ← mul_assoc, neg_smul,
    exp_neg_mul_exp_self (D.isNilpotent_N.smul _), one_mul]

/-- **Weil–Deligne parameters are the representations with exponential monodromy**, by
`(V, r, N) ↦ (w ↦ exp (τ w • N) * r w)`. -/
noncomputable def expRepEquiv : WeilDeligneParameter E W V deg q ≃
    {ρ : Representation E W V // ∃ N, ρ.HasExpMonodromy τ N} where
  toFun D := ⟨D.expRep hτ, D.N, D.hasExpMonodromy_expRep hτ⟩
  invFun ρ := ofExpMonodromy hτ hτ0 ρ.property.choose_spec
  left_inv D := ofExpMonodromy_expRep hτ hτ0 D _
  right_inv ρ := Subtype.ext (expRep_ofExpMonodromy hτ hτ0 ρ.property.choose_spec)

@[simp]
theorem coe_expRepEquiv_apply (D : WeilDeligneParameter E W V deg q) :
    (expRepEquiv hτ hτ0 D : Representation E W V) = D.expRep hτ :=
  (rfl)

/-- The inverse of `expRepEquiv` is `ofExpMonodromy`, for each witness `h`. This is not a
`simp` lemma: `N` occurs on the left side only in the proof `h`, so `simp` cannot find it. -/
theorem expRepEquiv_symm_mk {ρ : Representation E W V} {N : Module.End E V}
    (h : ρ.HasExpMonodromy τ N) :
    (expRepEquiv hτ hτ0).symm ⟨ρ, N, h⟩ = ofExpMonodromy hτ hτ0 h := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (expRep_ofExpMonodromy hτ hτ0 h).symm

/-! ### Change of the cocycle by a coboundary -/

section Coboundary

variable {τ' : W → E} (hτ' : ∀ w w', τ' (w * w') = τ' w + (q : E) ^ (deg w).toAdd * τ' w')
  (hτ0' : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, deg w = 1 ∧ τ' w ≠ 0)

/-- The operator `exp (-c • N)` intertwines the Weil actions of the parameters for `τ` and `τ'`. -/
private theorem exp_mul_ofExpMonodromy_r {ρ : Representation E W V} {N : Module.End E V}
    (h : ρ.HasExpMonodromy τ N) (h' : ρ.HasExpMonodromy τ' N) {c : E}
    (hc : ∀ w, τ' w = τ w + (1 - (q : E) ^ (deg w).toAdd) * c) (w : W) :
    exp (-c • N) * (ofExpMonodromy hτ hτ0 h).r w =
      (ofExpMonodromy hτ' hτ0' h').r w * exp (-c • N) := by
  have hadd (a b : E) : exp (a • N) * exp (b • N) = exp ((a + b) • N) := by
    rw [add_smul, exp_add_of_commute (((Commute.refl N).smul_left a).smul_right b)
      (h.isNilpotent.smul a) (h.isNilpotent.smul b)]
  have h1 := (ofExpMonodromy hτ hτ0 h).r_mul_exp_smul_N (-c) w
  have h2 : (ofExpMonodromy hτ' hτ0' h').r w =
      exp ((-((1 - (q : E) ^ (deg w).toAdd) * c)) • N) * (ofExpMonodromy hτ hτ0 h).r w := by
    rw [ofExpMonodromy_r_apply, ofExpMonodromy_r_apply, ← mul_assoc, hadd, hc, neg_add_rev]
  rw [ofExpMonodromy_N] at h1
  rw [h2, mul_assoc, h1, ← mul_assoc, hadd]
  congr 3
  ring

/-- **Independence of the cocycle in its cohomology class.** Let
`τ' w = τ w + (1 - q ^ deg w) * c`. The parameters that a representation `ρ` with monodromy `N` has
for `τ` and for `τ'` are isomorphic, by the automorphism `exp (-c • N)`. -/
noncomputable def isoOfExpMonodromy {ρ : Representation E W V} {N : Module.End E V}
    (h : ρ.HasExpMonodromy τ N) (h' : ρ.HasExpMonodromy τ' N) {c : E}
    (hc : ∀ w, τ' w = τ w + (1 - (q : E) ^ (deg w).toAdd) * c) :
    Iso (ofExpMonodromy hτ hτ0 h) (ofExpMonodromy hτ' hτ0' h') :=
  Iso.ofBijective
    { toLinearMap := exp (-c • N)
      isIntertwining' := exp_mul_ofExpMonodromy_r hτ hτ0 hτ' hτ0' h h' hc
      comp_N := by
        rw [ofExpMonodromy_N, ofExpMonodromy_N]
        exact Module.End.commute_exp_left_of_commute (g := N) (h.isNilpotent.smul _)
          (h.isNilpotent.smul _) (by rw [LinearMap.comp_smul, LinearMap.smul_comp]) }
    ((Module.End.isUnit_iff _).1 (h.isNilpotent.smul (-c)).isUnit_exp)

@[simp]
theorem isoOfExpMonodromy_apply {ρ : Representation E W V} {N : Module.End E V}
    (h : ρ.HasExpMonodromy τ N) (h' : ρ.HasExpMonodromy τ' N) {c : E}
    (hc : ∀ w, τ' w = τ w + (1 - (q : E) ^ (deg w).toAdd) * c) (v : V) :
    isoOfExpMonodromy hτ hτ0 hτ' hτ0' h h' hc v = exp (-c • N) v := by
  rw [isoOfExpMonodromy, Iso.coe_ofBijective]
  rfl

end Coboundary

omit [SeparatelyContinuousMul W]

variable {V'' : Type*} [AddCommGroup V''] [Module E V''] [Module ℚ V'']
  {D : WeilDeligneParameter E W V deg q} {D' : WeilDeligneParameter E W V' deg q}
  {D'' : WeilDeligneParameter E W V'' deg q}

/-- If each open subgroup contains an element `w` with `τ w ≠ 0`, then a linear map intertwines the
representations of two parameters exactly when it is a morphism of the parameters. -/
theorem intertwines_expRep_iff {f : V →ₗ[E] V'}
    (hτ1 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, τ w ≠ 0) :
    (∀ w, f ∘ₗ D.expRep hτ w = D'.expRep hτ w ∘ₗ f) ↔
      (∀ w, f ∘ₗ D.r w = D'.r w ∘ₗ f) ∧ f ∘ₗ D.N = D'.N ∘ₗ f := by
  have hexp (hN : f ∘ₗ D.N = D'.N ∘ₗ f) (a : E) : f ∘ₗ exp (a • D.N) = exp (a • D'.N) ∘ₗ f :=
    (Module.End.comp_exp_eq_exp_comp_iff (D.isNilpotent_N.smul a) (D'.isNilpotent_N.smul a)).mpr
      (by rw [LinearMap.comp_smul, hN, LinearMap.smul_comp])
  constructor
  · intro h
    have hN : f ∘ₗ D.N = D'.N ∘ₗ f :=
      (D.hasExpMonodromy_expRep hτ).comp_eq_comp (D'.hasExpMonodromy_expRep hτ) h
        fun U hU ↦ (hτ1 U hU).imp fun _ hw ↦ ⟨hw.1, hw.2.isUnit⟩
    refine ⟨fun w ↦ ?_, hN⟩
    have h1 := h w
    rw [expRep_apply, expRep_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, hexp hN, LinearMap.comp_assoc, LinearMap.comp_assoc] at h1
    exact (LinearMap.cancel_left
      ((Module.End.isUnit_iff _).mp (D'.isNilpotent_N.smul (τ w)).isUnit_exp).injective).mp h1
  · rintro ⟨hr, hN⟩ w
    rw [expRep_apply, expRep_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, hexp hN, LinearMap.comp_assoc, hr, LinearMap.comp_assoc]

/-- **Morphisms of parameters are the intertwining maps of their representations**, with the same
underlying linear map, if each open subgroup contains an element `w` with `τ w ≠ 0`. The bijection
is additive. -/
def homEquivIntertwiningMap
    (hτ1 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, τ w ≠ 0) :
    Hom D D' ≃+ (D.expRep hτ).IntertwiningMap (D'.expRep hτ) where
  toFun f := ⟨f.toLinearMap, (intertwines_expRep_iff hτ hτ1).mpr ⟨f.comp_r, f.comp_N⟩⟩
  invFun g := ⟨⟨g.toLinearMap, ((intertwines_expRep_iff hτ hτ1).mp g.isIntertwining').1⟩,
    ((intertwines_expRep_iff hτ hτ1).mp g.isIntertwining').2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by
    ext
    simp

@[simp]
theorem toLinearMap_homEquivIntertwiningMap
    (hτ1 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, τ w ≠ 0) (f : Hom D D') :
    (homEquivIntertwiningMap hτ hτ1 f).toLinearMap = f.toLinearMap :=
  (rfl)

@[simp]
theorem toLinearMap_homEquivIntertwiningMap_symm
    (hτ1 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, τ w ≠ 0)
    (g : (D.expRep hτ).IntertwiningMap (D'.expRep hτ)) :
    ((homEquivIntertwiningMap hτ hτ1).symm g).toLinearMap = g.toLinearMap :=
  (rfl)

@[simp]
theorem homEquivIntertwiningMap_apply_apply
    (hτ1 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, τ w ≠ 0) (f : Hom D D') (v : V) :
    homEquivIntertwiningMap hτ hτ1 f v = f v :=
  (rfl)

@[simp]
theorem homEquivIntertwiningMap_symm_apply_apply
    (hτ1 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, τ w ≠ 0)
    (g : (D.expRep hτ).IntertwiningMap (D'.expRep hτ)) (v : V) :
    (homEquivIntertwiningMap hτ hτ1).symm g v = g v :=
  (rfl)

/-- The identity morphism of a parameter corresponds to the identity intertwining map. -/
@[simp]
theorem homEquivIntertwiningMap_id
    (hτ1 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, τ w ≠ 0) :
    homEquivIntertwiningMap hτ hτ1 (Hom.id D) = .id (D.expRep hτ) := by
  ext
  simp

/-- The composition of morphisms of parameters corresponds to the composition of intertwining
maps. -/
@[simp]
theorem homEquivIntertwiningMap_comp
    (hτ1 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, τ w ≠ 0) (f : Hom D' D'')
    (g : Hom D D') :
    homEquivIntertwiningMap hτ hτ1 (f.comp g) =
      (homEquivIntertwiningMap hτ hτ1 f).comp (homEquivIntertwiningMap hτ hτ1 g) := by
  ext
  simp

/-- The identity intertwining map corresponds to the identity morphism of the parameter. -/
@[simp]
theorem homEquivIntertwiningMap_symm_id
    (hτ1 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, τ w ≠ 0) :
    (homEquivIntertwiningMap hτ hτ1).symm (.id (D.expRep hτ)) = Hom.id D :=
  (homEquivIntertwiningMap hτ hτ1).symm_apply_eq.mpr (homEquivIntertwiningMap_id hτ hτ1).symm

/-- The composition of intertwining maps corresponds to the composition of morphisms of
parameters. -/
@[simp]
theorem homEquivIntertwiningMap_symm_comp
    (hτ1 : ∀ U : Subgroup W, IsOpen (U : Set W) → ∃ w ∈ U, τ w ≠ 0)
    (f : (D'.expRep hτ).IntertwiningMap (D''.expRep hτ))
    (g : (D.expRep hτ).IntertwiningMap (D'.expRep hτ)) :
    (homEquivIntertwiningMap hτ hτ1).symm (f.comp g) =
      ((homEquivIntertwiningMap hτ hτ1).symm f).comp ((homEquivIntertwiningMap hτ hτ1).symm g) :=
  (homEquivIntertwiningMap hτ hτ1).symm_apply_eq.mpr <| by
    rw [homEquivIntertwiningMap_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end TauCeti.WeilDeligneParameter
