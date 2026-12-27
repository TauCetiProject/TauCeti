/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.RepresentationTheory.LevelForms.Basic
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# The supremum norm on level forms

Let `S_Γ(J, M)` be the level forms with values in a module `M` (`Representation.levelForms`),
for a right action `m ∣ u` of the level `J` on `M`. When the double coset space `Γ \ G / J` is
finite, evaluation at representatives `c q` identifies `S_Γ(J, M)` with the finite product
`∏_q M ^ (J ∩ (c q)⁻¹ Γ (c q))` of the stabilizer invariants (`Representation.levelFormsEquivPi`).
When `M` is seminormed, that product, `Representation.levelFormsPi`, carries the supremum norm,
`‖f‖ = max_q ‖f (c q)‖`; this is the Banach model of the level forms on which bounded and compact
operators, property (Pr) and Fredholm determinants are formulated for quaternionic forms with
analytic coefficients.

This file proves the basic properties of that norm. Nothing uses finiteness of the stabilizers
or any topology on `G`: finiteness of `Γ \ G / J` only makes the supremum a finite one.

* **Completeness.** If `M` is a complete Hausdorff uniform space and `J` acts by continuous
  maps, the model is complete (`Representation.completeSpace_levelFormsPi`); no norm is needed.
* **Values away from the representatives.** If `‖m ∣ u‖ ≤ C ‖m‖` for all `u ∈ J`, then every
  value of a level form satisfies `‖f g‖ ≤ C ‖f‖`
  (`Representation.norm_apply_le_mul_norm_levelFormsEquivPi`).
* **Change of representatives.** Changing the representatives multiplies the norm by at most `C`,
  and does not change it when `J` acts isometrically
  (`Representation.norm_levelFormsEquivPi_le_mul`,
  `Representation.norm_levelFormsEquivPi_eq_of_forall_norm_eq`). When `M` carries a topology
  and `J` acts continuously, the change of representatives is a continuous linear equivalence of
  the models (`Representation.levelFormsChangeRepEquiv`), with the same bounds for seminormed `M`
  (`Representation.norm_levelFormsChangeRepEquiv_apply_le`,
  `Representation.norm_levelFormsChangeRepEquiv_apply`).
* **Coefficient maps.** A coefficient map with `‖φ m‖ ≤ K ‖m‖` induces a map on level forms with
  the same bound (`Representation.norm_levelFormsEquivPi_levelFormsMap_le`).
* **Change of level.** For `J' ≤ J`, restriction `S_Γ(J, M) → S_Γ(J', M)` has norm at most `C`
  for any choice of representatives on both sides
  (`Representation.norm_levelFormsEquivPi_levelFormsRes_le`). When `J'` has finite index, the
  trace `S_Γ(J', M) → S_Γ(J, M)` has norm at most `[J : J'] C`, and at most `C` when the norm of
  `M` is ultrametric (`Representation.norm_levelFormsEquivPi_levelFormsTrace_le_relIndex_mul`,
  `Representation.norm_levelFormsEquivPi_levelFormsTrace_le`).

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations*, LMS Lecture Note
  Ser. 320 (2007), 59–120, §10, for the Banach spaces of overconvergent automorphic forms on a
  definite quaternion algebra, identified with a finite sum of stabilizer invariants.
* D. Loeffler, *Overconvergent algebraic automorphic forms*, Proc. LMS 102 (2011),
  Definition 3.3.2 and Proposition 3.3.3, for module-valued level forms and their evaluation
  at representatives of the class set.
-/

public section

open MulOpposite
open scoped NNReal
open TauCeti (mackeySubgroup)

namespace Representation

variable {G : Type*} [Group G] {J : Subgroup G}

variable {R M : Type*} [CommRing R] {Γ : Subgroup G}

section Completeness

variable [AddCommGroup M] [UniformSpace M] [Module R M] {ρ : Representation R Jᵐᵒᵖ M}

/-- **Completeness.** If `M` is complete and Hausdorff and the level acts by continuous maps, the
product of stabilizer invariants `levelFormsPi ρ Γ c` modelling the level forms is complete. -/
theorem completeSpace_levelFormsPi [CompleteSpace M] [T2Space M]
    (hρ : ∀ u : J, Continuous (ρ (op u))) (c : DoubleCoset.Quotient (Γ : Set G) J → G) :
    CompleteSpace (levelFormsPi ρ Γ c) := by
  have (q : DoubleCoset.Quotient (Γ : Set G) J) : CompleteSpace (invariants
      (ρ.comp (MonoidHom.op ((mackeySubgroup (c q)⁻¹ Γ J).subgroupOf J).subtype))) :=
    IsClosed.completeSpace_coe (hs := isClosed_invariants fun _ ↦ hρ _)
  infer_instance

end Completeness

section Representatives

variable [SeminormedAddCommGroup M] [Module R M] {ρ : Representation R Jᵐᵒᵖ M}

variable {c : DoubleCoset.Quotient (Γ : Set G) J → G} (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
  [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]

/-- The norm of a level form in the Banach model is at most `r` exactly when all its values at
the representatives are. -/
theorem norm_levelFormsEquivPi_le_iff (f : ρ.levelForms Γ) {r : ℝ} :
    ‖levelFormsEquivPi ρ Γ c hc f‖ ≤ r ↔ ∀ q, ‖(f : G → M) (c q)‖ ≤ r := by
  have : Nonempty (DoubleCoset.Quotient (Γ : Set G) J) := ⟨DoubleCoset.mk Γ J 1⟩
  simp only [pi_norm_le_iff_of_nonempty, ← Submodule.norm_coe, coe_levelFormsEquivPi_apply]

/-- A value of a level form at a representative is bounded by its norm in the Banach model. -/
theorem norm_apply_le_norm_levelFormsEquivPi (f : ρ.levelForms Γ)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    ‖(f : G → M) (c q)‖ ≤ ‖levelFormsEquivPi ρ Γ c hc f‖ :=
  (norm_levelFormsEquivPi_le_iff hc f).mp le_rfl q

/-- **Values away from the representatives.** If the level acts with `‖m ∣ u‖ ≤ C ‖m‖`, then every
value of a level form is bounded by `C` times its norm in the Banach model. -/
theorem norm_apply_le_mul_norm_levelFormsEquivPi {C : ℝ≥0}
    (hC : ∀ (u : J) (m : M), ‖ρ (op u) m‖ ≤ C * ‖m‖) (f : ρ.levelForms Γ) (g : G) :
    ‖(f : G → M) g‖ ≤ C * ‖levelFormsEquivPi ρ Γ c hc f‖ := by
  -- Write `g = γ * c q * u`, so that `f g = f (c q) ∣ u`.
  obtain ⟨⟨γ, u⟩, hg⟩ := Γ.exists_eq_mul_doubleCosetRep_mul hc g
  rw [hg, levelForms_apply_mul_right f u, levelForms_apply_mul_left f γ.property]
  exact (hC u _).trans
    (mul_le_mul_of_nonneg_left (norm_apply_le_norm_levelFormsEquivPi hc f _) C.coe_nonneg)

variable {c' : DoubleCoset.Quotient (Γ : Set G) J → G} (hc' : ∀ q, DoubleCoset.mk Γ J (c' q) = q)

/-- **Change of representatives.** If the level acts with `‖m ∣ u‖ ≤ C ‖m‖`, the norms of a level
form in the Banach models at two systems of representatives differ by a factor of at most `C`. -/
theorem norm_levelFormsEquivPi_le_mul {C : ℝ≥0}
    (hC : ∀ (u : J) (m : M), ‖ρ (op u) m‖ ≤ C * ‖m‖) (f : ρ.levelForms Γ) :
    ‖levelFormsEquivPi ρ Γ c' hc' f‖ ≤ C * ‖levelFormsEquivPi ρ Γ c hc f‖ :=
  (norm_levelFormsEquivPi_le_iff hc' f).mpr fun _ ↦
    norm_apply_le_mul_norm_levelFormsEquivPi hc hC f _

/-- When the level acts isometrically, the norm of a level form in the Banach model does not
depend on the representatives. -/
theorem norm_levelFormsEquivPi_eq_of_forall_norm_eq
    (hiso : ∀ (u : J) (m : M), ‖ρ (op u) m‖ = ‖m‖) (f : ρ.levelForms Γ) :
    ‖levelFormsEquivPi ρ Γ c' hc' f‖ = ‖levelFormsEquivPi ρ Γ c hc f‖ := by
  have hC (u : J) (m : M) : ‖ρ (op u) m‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖m‖ := by simp [hiso]
  exact le_antisymm (by simpa using norm_levelFormsEquivPi_le_mul hc hc' hC f)
    (by simpa using norm_levelFormsEquivPi_le_mul hc' hc hC f)

end Representatives

section ChangeRep

variable [AddCommGroup M] [Module R M] {ρ : Representation R Jᵐᵒᵖ M}

variable {c c' : DoubleCoset.Quotient (Γ : Set G) J → G}
  (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) (hc' : ∀ q, DoubleCoset.mk Γ J (c' q) = q)

/-- The coordinates of the change of representatives: if `c' q = γ * c q * u`, the coordinate at
`q` is `m ↦ m q ∣ u`. -/
private theorem coe_levelFormsEquivPi_symm_apply_of_eq (m : levelFormsPi ρ Γ c)
    {q : DoubleCoset.Quotient (Γ : Set G) J} {γ : G} (hγ : γ ∈ Γ) {u : J}
    (h : c' q = γ * c q * u) :
    (levelFormsEquivPi ρ Γ c' hc' ((levelFormsEquivPi ρ Γ c hc).symm m) q : M) =
      ρ (op u) (m q) := by
  rw [coe_levelFormsEquivPi_apply, h, levelFormsEquivPi_symm_apply c hc m q hγ u]

variable [TopologicalSpace M]

/-- If the level acts by continuous maps, the change of representatives between the models
`levelFormsPi ρ Γ c` and `levelFormsPi ρ Γ c'` is continuous. -/
private theorem continuous_levelFormsEquivPi_symm (hρ : ∀ u : J, Continuous (ρ (op u))) :
    Continuous fun m : levelFormsPi ρ Γ c ↦
      levelFormsEquivPi ρ Γ c' hc' ((levelFormsEquivPi ρ Γ c hc).symm m) := by
  refine continuous_pi fun q ↦ continuous_induced_rng.mpr ?_
  obtain ⟨⟨γ, u⟩, h⟩ := Γ.exists_eq_mul_doubleCosetRep_mul hc (c' q)
  rw [hc' q] at h
  exact (continuous_congr fun m ↦
    (coe_levelFormsEquivPi_symm_apply_of_eq hc hc' m γ.property h).symm).mp
    ((hρ u).comp (continuous_subtypeVal.comp (continuous_apply q)))

/-- **Change of representatives** as a continuous linear equivalence between the models
`levelFormsPi ρ Γ c` and `levelFormsPi ρ Γ c'` at two systems of representatives `c` and `c'` of
`Γ \ G / J`, for a level acting by continuous maps. It sends the model of a level form at `c` to
its model at `c'` (`Representation.levelFormsChangeRepEquiv_levelFormsEquivPi`). -/
noncomputable def levelFormsChangeRepEquiv (hρ : ∀ u : J, Continuous (ρ (op u))) :
    levelFormsPi ρ Γ c ≃L[R] levelFormsPi ρ Γ c' where
  toLinearEquiv := (levelFormsEquivPi ρ Γ c hc).symm.trans (levelFormsEquivPi ρ Γ c' hc')
  continuous_toFun := continuous_levelFormsEquivPi_symm hc hc' hρ
  continuous_invFun := continuous_levelFormsEquivPi_symm hc' hc hρ

/-- The change of representatives reconstructs the level form from its values at `c` and
evaluates it at `c'`. -/
theorem levelFormsChangeRepEquiv_apply (hρ : ∀ u : J, Continuous (ρ (op u)))
    (m : levelFormsPi ρ Γ c) :
    levelFormsChangeRepEquiv hc hc' hρ m =
      levelFormsEquivPi ρ Γ c' hc' ((levelFormsEquivPi ρ Γ c hc).symm m) :=
  (rfl)

/-- The coordinates of the change of representatives: if `c' q = γ * c q * u` with `γ ∈ Γ` and
`u ∈ J`, the coordinate at `q` of the image of `m` is `m q ∣ u`. -/
theorem coe_levelFormsChangeRepEquiv_apply (hρ : ∀ u : J, Continuous (ρ (op u)))
    (m : levelFormsPi ρ Γ c) {q : DoubleCoset.Quotient (Γ : Set G) J} {γ : G} (hγ : γ ∈ Γ)
    {u : J} (h : c' q = γ * c q * u) :
    (levelFormsChangeRepEquiv hc hc' hρ m q : M) = ρ (op u) (m q) :=
  coe_levelFormsEquivPi_symm_apply_of_eq hc hc' m hγ h

/-- The change of representatives sends the model of a level form at `c` to its model at `c'`. -/
@[simp]
theorem levelFormsChangeRepEquiv_levelFormsEquivPi (hρ : ∀ u : J, Continuous (ρ (op u)))
    (f : ρ.levelForms Γ) :
    levelFormsChangeRepEquiv hc hc' hρ (levelFormsEquivPi ρ Γ c hc f) =
      levelFormsEquivPi ρ Γ c' hc' f := by
  rw [levelFormsChangeRepEquiv_apply, LinearEquiv.symm_apply_apply]

/-- The inverse of the change of representatives from `c` to `c'` is the change from `c'` to
`c`. -/
@[simp]
theorem levelFormsChangeRepEquiv_symm (hρ : ∀ u : J, Continuous (ρ (op u))) :
    (levelFormsChangeRepEquiv hc hc' hρ).symm = levelFormsChangeRepEquiv hc' hc hρ := by
  refine ContinuousLinearEquiv.ext (funext fun m ↦ ?_)
  obtain ⟨f, rfl⟩ := (levelFormsEquivPi ρ Γ c' hc').surjective m
  apply (levelFormsChangeRepEquiv hc hc' hρ).symm_apply_eq.mpr
  simp

/-- Changing the representatives from `c` to `c'` and then from `c'` to `c''` is changing them
from `c` to `c''`. -/
@[simp]
theorem levelFormsChangeRepEquiv_trans {c'' : DoubleCoset.Quotient (Γ : Set G) J → G}
    (hc'' : ∀ q, DoubleCoset.mk Γ J (c'' q) = q) (hρ : ∀ u : J, Continuous (ρ (op u))) :
    (levelFormsChangeRepEquiv hc hc' hρ).trans (levelFormsChangeRepEquiv hc' hc'' hρ) =
      levelFormsChangeRepEquiv hc hc'' hρ := by
  refine ContinuousLinearEquiv.ext (funext fun m ↦ ?_)
  obtain ⟨f, rfl⟩ := (levelFormsEquivPi ρ Γ c hc).surjective m
  simp

/-- Changing the representatives from `c` to themselves is the identity. -/
@[simp]
theorem levelFormsChangeRepEquiv_self (hρ : ∀ u : J, Continuous (ρ (op u))) :
    levelFormsChangeRepEquiv hc hc hρ = ContinuousLinearEquiv.refl R (levelFormsPi ρ Γ c) := by
  refine ContinuousLinearEquiv.ext (funext fun m ↦ ?_)
  obtain ⟨f, rfl⟩ := (levelFormsEquivPi ρ Γ c hc).surjective m
  simp

end ChangeRep

variable [SeminormedAddCommGroup M] [Module R M] {ρ : Representation R Jᵐᵒᵖ M}

section ChangeRepNorm

variable {c c' : DoubleCoset.Quotient (Γ : Set G) J → G}
  (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) (hc' : ∀ q, DoubleCoset.mk Γ J (c' q) = q)

/-- If the level acts with `‖m ∣ u‖ ≤ C ‖m‖`, the change of representatives multiplies norms by
at most `C`. -/
theorem norm_levelFormsChangeRepEquiv_apply_le [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
    (hρ : ∀ u : J, Continuous (ρ (op u))) {C : ℝ≥0}
    (hC : ∀ (u : J) (m : M), ‖ρ (op u) m‖ ≤ C * ‖m‖) (m : levelFormsPi ρ Γ c) :
    ‖levelFormsChangeRepEquiv hc hc' hρ m‖ ≤ C * ‖m‖ := by
  obtain ⟨f, rfl⟩ := (levelFormsEquivPi ρ Γ c hc).surjective m
  rw [levelFormsChangeRepEquiv_levelFormsEquivPi]
  exact norm_levelFormsEquivPi_le_mul hc hc' hC f

/-- When the level acts isometrically, the change of representatives is an isometry. -/
theorem norm_levelFormsChangeRepEquiv_apply [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
    (hρ : ∀ u : J, Continuous (ρ (op u))) (hiso : ∀ (u : J) (m : M), ‖ρ (op u) m‖ = ‖m‖)
    (m : levelFormsPi ρ Γ c) :
    ‖levelFormsChangeRepEquiv hc hc' hρ m‖ = ‖m‖ := by
  obtain ⟨f, rfl⟩ := (levelFormsEquivPi ρ Γ c hc).surjective m
  rw [levelFormsChangeRepEquiv_levelFormsEquivPi]
  exact norm_levelFormsEquivPi_eq_of_forall_norm_eq hc hc' hiso f

end ChangeRepNorm

section Map

variable {N : Type*} [SeminormedAddCommGroup N] [Module R N] {σ : Representation R Jᵐᵒᵖ N}
  {c : DoubleCoset.Quotient (Γ : Set G) J → G} (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
  [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]

/-- **Coefficient maps.** A `J`-equivariant coefficient map with `‖φ m‖ ≤ K ‖m‖` induces a map on
level forms with the same bound in the Banach models. -/
theorem norm_levelFormsEquivPi_levelFormsMap_le (φ : IntertwiningMap ρ σ) {K : ℝ≥0}
    (hφ : ∀ m, ‖φ m‖ ≤ K * ‖m‖) (f : ρ.levelForms Γ) :
    ‖levelFormsEquivPi σ Γ c hc (levelFormsMap Γ φ f)‖ ≤ K * ‖levelFormsEquivPi ρ Γ c hc f‖ :=
  (norm_levelFormsEquivPi_le_iff hc _).mpr fun q ↦ by
    rw [coe_levelFormsMap_apply, Function.comp_apply]
    exact (hφ _).trans (mul_le_mul_of_nonneg_left (norm_apply_le_norm_levelFormsEquivPi hc f q)
      K.coe_nonneg)

end Map

section Level

variable {J' : Subgroup G} (h : J' ≤ J)
  {c : DoubleCoset.Quotient (Γ : Set G) J → G} (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
  {c' : DoubleCoset.Quotient (Γ : Set G) J' → G} (hc' : ∀ q, DoubleCoset.mk Γ J' (c' q) = q)
  {C : ℝ≥0} (hC : ∀ (u : J) (m : M), ‖ρ (op u) m‖ ≤ C * ‖m‖)

include hC in
/-- **Restriction.** If the level `J` acts with `‖m ∣ u‖ ≤ C ‖m‖`, restriction of level forms
to a smaller level `J'` has norm at most `C` in the Banach models, for any representatives
`c` of `Γ \ G / J` and `c'` of `Γ \ G / J'`. -/
theorem norm_levelFormsEquivPi_levelFormsRes_le [Fintype (DoubleCoset.Quotient (Γ : Set G) J)]
    [Fintype (DoubleCoset.Quotient (Γ : Set G) J')] (f : ρ.levelForms Γ) :
    ‖levelFormsEquivPi (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ c' hc'
        (levelFormsRes ρ Γ h f)‖ ≤ C * ‖levelFormsEquivPi ρ Γ c hc f‖ :=
  (norm_levelFormsEquivPi_le_iff hc' _).mpr fun _ ↦ by
    rw [coe_levelFormsRes_apply]
    exact norm_apply_le_mul_norm_levelFormsEquivPi hc hC f _

include hC in
/-- A value of a level form of the smaller level `J'`, moved by an element of the larger level
`J`, is bounded by `C` times its norm in the Banach model. These are the terms of the trace. -/
private theorem norm_apply_apply_le_mul_norm_levelFormsEquivPi
    [Fintype (DoubleCoset.Quotient (Γ : Set G) J')]
    (f : levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ) (g : G) (u : J) :
    ‖ρ (op u) ((f : G → M) g)‖ ≤
      C * ‖levelFormsEquivPi (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ c' hc' f‖ := by
  -- Write `g = γ * c' q * u'`, so that `f g ∣ u = f (c' q) ∣ (u' * u)`.
  obtain ⟨⟨γ, u'⟩, hg⟩ := Γ.exists_eq_mul_doubleCosetRep_mul hc' g
  rw [hg, levelForms_apply_mul_right f u', levelForms_apply_mul_left f γ.property]
  simp only [MonoidHom.comp_apply, MonoidHom.op_apply_apply, Function.comp_apply, unop_op,
    apply_op_apply_op]
  exact (hC _ _).trans
    (mul_le_mul_of_nonneg_left (norm_apply_le_norm_levelFormsEquivPi hc' f _) C.coe_nonneg)

variable [J'.IsFiniteRelIndex J]

include hC in
/-- **Trace.** If the level `J` acts with `‖m ∣ u‖ ≤ C ‖m‖`, the trace from a level `J'` of
finite index in `J` has norm at most `[J : J'] C` in the Banach models, for any representatives
`c` of `Γ \ G / J` and `c'` of `Γ \ G / J'`. -/
theorem norm_levelFormsEquivPi_levelFormsTrace_le_relIndex_mul
    [Fintype (DoubleCoset.Quotient (Γ : Set G) J)] [Fintype (DoubleCoset.Quotient (Γ : Set G) J')]
    (f : levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ) :
    ‖levelFormsEquivPi ρ Γ c hc (levelFormsTrace ρ Γ h f)‖ ≤
      J'.relIndex J * C *
        ‖levelFormsEquivPi (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ c' hc' f‖ := by
  let _ := Fintype.ofFinite (J ⧸ J'.subgroupOf J)
  refine (norm_levelFormsEquivPi_le_iff hc _).mpr fun q ↦ ?_
  have hcard : (J'.relIndex J : ℝ) = (Finset.univ : Finset (J ⧸ J'.subgroupOf J)).card := by
    simp [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [levelFormsTrace_apply ρ Γ h f (fun x ↦ x.out) (fun x ↦ QuotientGroup.out_eq' x),
    mul_assoc, hcard, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun x _ ↦
    norm_apply_apply_le_mul_norm_levelFormsEquivPi h hc' hC f _ _)

include hC in
/-- **Trace, ultrametric case.** If the norm of `M` is ultrametric and the level `J` acts with
`‖m ∣ u‖ ≤ C ‖m‖`, the trace from a level `J'` of finite index in `J` has norm at most `C` in the
Banach models, for any representatives `c` of `Γ \ G / J` and `c'` of `Γ \ G / J'`. -/
theorem norm_levelFormsEquivPi_levelFormsTrace_le [IsUltrametricDist M]
    [Fintype (DoubleCoset.Quotient (Γ : Set G) J)] [Fintype (DoubleCoset.Quotient (Γ : Set G) J')]
    (f : levelForms (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ) :
    ‖levelFormsEquivPi ρ Γ c hc (levelFormsTrace ρ Γ h f)‖ ≤
      C * ‖levelFormsEquivPi (ρ.comp (MonoidHom.op (Subgroup.inclusion h))) Γ c' hc' f‖ := by
  let _ := Fintype.ofFinite (J ⧸ J'.subgroupOf J)
  refine (norm_levelFormsEquivPi_le_iff hc _).mpr fun q ↦ ?_
  rw [levelFormsTrace_apply ρ Γ h f (fun x ↦ x.out) (fun x ↦ QuotientGroup.out_eq' x)]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ ↦
    norm_apply_apply_le_mul_norm_levelFormsEquivPi h hc' hC f _ _

end Level

end Representation
