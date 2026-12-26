/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.RepresentationTheory.RepresentationRing.AugmentationIdeal
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.AdicCompletion.InitialTopology
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# The completed representation ring

Let `R(G)` be the representation ring of `G` over a field `k`, with augmentation ideal `I_G`. The
**completed representation ring** `R(G)^` is the `I_G`-adic completion of `R(G)`, with its adic
topology. By the theorem of Atiyah it is `K⁰(BG)` for a finite group `G` and `k = ℂ`. The virtual
dimension extends to `R(G)^ →+* ℤ`, and its kernel `C_G` is the completed augmentation ideal. As a
topological group

`R(G)^ ≃ ℤ × C_G`,

naturally for restriction along group homomorphisms.

The group `C_G` is the inverse limit of the quotients `I_G / I_G ^ n`. If `G` is finite of order
invertible in `k`, then these are finite, so `C_G` is a compact Hausdorff group. The ring `R(G)^` is
not compact, because of the factor `ℤ`.

## Main definitions

* `TauCeti.completedRepRing k G`: the `I_G`-adic completion of `R(G)`.
* `TauCeti.completedRepRingFinrank k G`: the virtual dimension `R(G)^ →+* ℤ`.
* `TauCeti.completedRepRingAugmentationIdeal k G`: its kernel `C_G`.
* `TauCeti.completedRepRingRes k φ`: restriction `R(H)^ →+* R(G)^` along `φ : G →* H`, and
  `TauCeti.completedRepRingAugmentationRes k φ`: the induced map `C_H →+ C_G`.
* `TauCeti.completedRepRingEquivProd k G`: the splitting `R(G)^ ≃ ℤ × C_G`.

## Main results

* `TauCeti.completedRepRingAugmentationIdeal_eq_map`: `C_G = I_G · R(G)^` if `G` is finite of order
  invertible in `k`. More generally `TauCeti.completedRepRingAugmentationIdeal_eq_map_of_fg` proves
  this if `I_G` is finitely generated.
* `TauCeti.mem_completedRepRingAugmentationIdeal_iff_forall`: `C_G` is the limit of the
  `I_G / I_G ^ n`.
* `TauCeti.compactSpace_completedRepRingAugmentationIdeal`: `C_G` is compact if `G` is finite of
  order invertible in `k`.
* `TauCeti.evalₐ_completedRepRingRes`: restriction reduces modulo `I_G ^ n` to restriction of
  representations.
* `TauCeti.continuous_completedRepRingRes`: restriction is continuous.

## References

* M. F. Atiyah, *Characters and cohomology of finite groups*, Publ. Math. IHÉS 9 (1961), 23–64.
* M. F. Atiyah, G. B. Segal, *Equivariant K-theory and completion*, J. Differential Geom. 3 (1969),
  1–18.
-/

public section

noncomputable section

namespace TauCeti

open AdicCompletion

universe u v v' v''

section Monoid

variable (k : Type u) (G : Type v) [Field k] [Monoid G]

/-- **The completed representation ring** `R(G)^`: the completion of the representation ring at its
augmentation ideal. -/
abbrev completedRepRing : Type (max u v) :=
  AdicCompletion (repRingAugmentationIdeal k G) (repRing k G)

/-- The completed representation ring has the adic topology of the extension of the augmentation
ideal. -/
instance : TopologicalSpace (completedRepRing k G) :=
  ((repRingAugmentationIdeal k G).map
    (algebraMap (repRing k G) (completedRepRing k G))).adicTopology

/-- The topology of the completed representation ring is the adic topology of the extension of the
augmentation ideal. -/
theorem isAdic_completedRepRing :
    IsAdic ((repRingAugmentationIdeal k G).map
      (algebraMap (repRing k G) (completedRepRing k G))) :=
  (rfl)

instance : IsTopologicalRing (completedRepRing k G) :=
  (Ideal.nonarchimedean _).toIsTopologicalRing

instance : T2Space (completedRepRing k G) :=
  (isAdic_completedRepRing k G).isHausdorff_iff.1 <|
    IsHausdorff.map_algebraMap_iff.2 inferInstance

/-- **The virtual dimension** of an element of the completed representation ring. -/
def completedRepRingFinrank : completedRepRing k G →+* ℤ :=
  (Ideal.Quotient.lift (repRingAugmentationIdeal k G) (repRingFinrank k G)
    fun _ ↦ mem_repRingAugmentationIdeal_iff.1).comp
    (evalOneₐ (repRingAugmentationIdeal k G) : completedRepRing k G →+* _)

/-- **The completed augmentation ideal** `C_G`: the elements of the completed representation ring of
virtual dimension zero. -/
def completedRepRingAugmentationIdeal : Ideal (completedRepRing k G) :=
  RingHom.ker (completedRepRingFinrank k G)

/-- The completed augmentation ideal is the kernel of the virtual dimension. -/
theorem completedRepRingAugmentationIdeal_def :
    completedRepRingAugmentationIdeal k G = RingHom.ker (completedRepRingFinrank k G) :=
  (rfl)

variable {k G}

/-- The virtual dimension on the completion extends the one on the representation ring. -/
@[simp]
theorem completedRepRingFinrank_of (x : repRing k G) :
    completedRepRingFinrank k G (of _ _ x) = repRingFinrank k G x := by
  simp [completedRepRingFinrank]

/-- An element of the completed representation ring is in the completed augmentation ideal if and
only if its virtual dimension is zero. -/
@[simp]
theorem mem_completedRepRingAugmentationIdeal_iff {x : completedRepRing k G} :
    x ∈ completedRepRingAugmentationIdeal k G ↔ completedRepRingFinrank k G x = 0 := by
  rw [completedRepRingAugmentationIdeal_def, RingHom.mem_ker]

/-- The virtual dimension is zero exactly on the elements that vanish modulo the augmentation
ideal. -/
theorem completedRepRingFinrank_eq_zero_iff {x : completedRepRing k G} :
    completedRepRingFinrank k G x = 0 ↔ evalOneₐ (repRingAugmentationIdeal k G) x = 0 := by
  have h : Function.Injective (Ideal.Quotient.lift (repRingAugmentationIdeal k G)
      (repRingFinrank k G) fun _ ↦ mem_repRingAugmentationIdeal_iff.1) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ fun _ ↦ mem_repRingAugmentationIdeal_iff.2
  rw [completedRepRingFinrank, RingHom.comp_apply, RingHom.coe_coe, map_eq_zero_iff _ h]

/-- **The completed augmentation ideal is the inverse limit of the `I_G / I_G ^ n`.** -/
theorem mem_completedRepRingAugmentationIdeal_iff_forall {x : completedRepRing k G} :
    x ∈ completedRepRingAugmentationIdeal k G ↔ ∀ n, evalₐ (repRingAugmentationIdeal k G) n x ∈
      (repRingAugmentationIdeal k G).map
        (Ideal.Quotient.mk (repRingAugmentationIdeal k G ^ n)) := by
  rw [mem_completedRepRingAugmentationIdeal_iff, completedRepRingFinrank_eq_zero_iff,
    evalOneₐ_eq_zero_iff_forall]

/-- The virtual dimension is computed by a representative modulo the augmentation ideal. -/
theorem completedRepRingFinrank_eq_of_mk_eq {x : completedRepRing k G} {r : repRing k G}
    (h : Ideal.Quotient.mk _ r = evalₐ (repRingAugmentationIdeal k G) 1 x) :
    completedRepRingFinrank k G x = repRingFinrank k G r := by
  rw [completedRepRingFinrank, RingHom.comp_apply, RingHom.coe_coe, ← factorₐ_evalₐ_one, ← h]
  simp

/-- If the augmentation ideal is finitely generated, the completed augmentation ideal is its
extension to the completion. -/
theorem completedRepRingAugmentationIdeal_eq_map_of_fg (h : (repRingAugmentationIdeal k G).FG) :
    completedRepRingAugmentationIdeal k G = (repRingAugmentationIdeal k G).map
      (algebraMap (repRing k G) (completedRepRing k G)) := by
  ext x
  rw [mem_completedRepRingAugmentationIdeal_iff, completedRepRingFinrank_eq_zero_iff,
    ← ker_evalOneₐ_eq_map _ h, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- The virtual dimension is continuous for the discrete topology on `ℤ`. -/
theorem continuous_completedRepRingFinrank : Continuous (completedRepRingFinrank k G) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, _root_.map_zero, nhds_discrete ℤ, Filter.tendsto_pure]
  refine Filter.mem_of_superset
    ((isAdic_completedRepRing k G).hasBasis_nhds_zero.mem_of_mem (i := 1) trivial) fun x hx ↦ ?_
  have h : (repRingAugmentationIdeal k G).map (algebraMap (repRing k G) (completedRepRing k G)) ≤
      completedRepRingAugmentationIdeal k G :=
    Ideal.map_le_iff_le_comap.2 fun y hy ↦ by
      simpa [AdicCompletion.algebraMap_apply] using hy
  exact mem_completedRepRingAugmentationIdeal_iff.1 (h (by simpa using hx))

/-- The completed augmentation ideal of a trivial group is zero. -/
@[simp]
theorem completedRepRingAugmentationIdeal_eq_bot [Subsingleton G] :
    completedRepRingAugmentationIdeal k G = ⊥ := by
  rw [completedRepRingAugmentationIdeal_eq_map_of_fg (by
    rw [repRingAugmentationIdeal_eq_bot]; exact Submodule.fg_bot)]
  simp

/-! ### The splitting -/

variable (k G) in
/-- **The splitting `R(G)^ ≃ ℤ × C_G`** of the completed representation ring into the virtual
dimension and the completed augmentation ideal, as topological groups. It sends `x` to
`(dim x, x - dim x)`. -/
def completedRepRingEquivProd :
    completedRepRing k G ≃ₜ+ ℤ × completedRepRingAugmentationIdeal k G :=
  let f₁ : completedRepRing k G →L[ℤ] ℤ :=
    ⟨(completedRepRingFinrank k G).toAddMonoidHom.toIntLinearMap,
      continuous_completedRepRingFinrank⟩
  let f₂ : ℤ →L[ℤ] completedRepRing k G :=
    ⟨(Int.castAddHom _).toIntLinearMap, continuous_of_discreteTopology⟩
  have h : Function.RightInverse f₂ f₁ := fun n ↦ by simp [f₁, f₂]
  have hker : f₁.ker = (completedRepRingAugmentationIdeal k G).restrictScalars ℤ := by
    ext x
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_completedRepRingAugmentationIdeal_iff]
    simp [f₁]
  ((ContinuousLinearEquiv.equivOfRightInverse f₁ f₂ h).trans
    ((ContinuousLinearEquiv.refl ℤ ℤ).prodCongr (.ofEq _ _ hker))).toContinuousAddEquiv

/-- The first component of the splitting is the virtual dimension. -/
@[simp]
theorem completedRepRingEquivProd_apply_fst (x : completedRepRing k G) :
    (completedRepRingEquivProd k G x).1 = completedRepRingFinrank k G x :=
  -- This is `ContinuousLinearEquiv.fst_equivOfRightInverse`, which holds by definition. It does not
  -- rewrite here, because the splitting identifies `C_G` with its restriction of scalars to `ℤ`.
  (rfl)

/-- The second component of the splitting is the difference with the virtual dimension. -/
@[simp]
theorem coe_completedRepRingEquivProd_apply_snd (x : completedRepRing k G) :
    ((completedRepRingEquivProd k G x).2 : completedRepRing k G) =
      x - completedRepRingFinrank k G x :=
  -- This is `ContinuousLinearEquiv.snd_equivOfRightInverse`, which holds by definition:
  -- `ContinuousLinearEquiv.ofEq` and restriction of scalars do not change the underlying element.
  (rfl)

/-- The inverse of the splitting is addition. -/
@[simp]
theorem completedRepRingEquivProd_symm_apply (p : ℤ × completedRepRingAugmentationIdeal k G) :
    (completedRepRingEquivProd k G).symm p =
      (p.1 : completedRepRing k G) + (p.2 : completedRepRing k G) := by
  apply (completedRepRingEquivProd k G).injective
  rw [ContinuousAddEquiv.apply_symm_apply]
  ext <;> simp [mem_completedRepRingAugmentationIdeal_iff.1 p.2.property]

end Monoid

section Restriction

variable {k : Type u} [Field k] {G : Type v} {H : Type v'} {K : Type v''} [Monoid G] [Monoid H]
  [Monoid K]

private theorem repRingAugmentationIdeal_le_comap_toIntAlgHom (φ : G →* H) :
    repRingAugmentationIdeal k H ≤
      (repRingAugmentationIdeal k G).comap (repRingRes k φ).toIntAlgHom := fun x hx ↦ by
  simpa using hx

variable (k) in
/-- **Restriction of completed representation rings** along a monoid homomorphism `φ : G →* H`. -/
def completedRepRingRes (φ : G →* H) : completedRepRing k H →+* completedRepRing k G :=
  (mapₐ (repRingRes k φ).toIntAlgHom (repRingAugmentationIdeal_le_comap_toIntAlgHom φ) :
    _ →ₐ[ℤ] completedRepRing k G)

private theorem completedRepRingRes_apply (φ : G →* H) (x : completedRepRing k H) :
    completedRepRingRes k φ x = mapₐ (repRingRes k φ).toIntAlgHom
      (repRingAugmentationIdeal_le_comap_toIntAlgHom φ) x :=
  rfl

/-- **Restriction modulo `I_G ^ n`**: it is the map `R(H) / I_H ^ n → R(G) / I_G ^ n` induced by
restriction of representations. -/
@[simp]
theorem evalₐ_completedRepRingRes (φ : G →* H) (n : ℕ) (x : completedRepRing k H) :
    evalₐ (repRingAugmentationIdeal k G) n (completedRepRingRes k φ x) =
      Ideal.quotientMap (repRingAugmentationIdeal k G ^ n) (repRingRes k φ)
        ((Ideal.pow_right_mono (comap_repRingRes_repRingAugmentationIdeal φ).ge n).trans
          (Ideal.le_comap_pow _ n))
        (evalₐ (repRingAugmentationIdeal k H) n x) := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ (repRingAugmentationIdeal k H) n x)
  rw [completedRepRingRes_apply, evalₐ_mapₐ, ← hr]
  simp

/-- Restriction on the completion extends restriction of representations. -/
@[simp]
theorem completedRepRingRes_of (φ : G →* H) (x : repRing k H) :
    completedRepRingRes k φ (of _ _ x) = of _ _ (repRingRes k φ x) := by
  rw [completedRepRingRes_apply, mapₐ_of, RingHom.toIntAlgHom_apply]

/-- Restriction along the identity is the identity. -/
@[simp]
theorem completedRepRingRes_id :
    completedRepRingRes k (MonoidHom.id G) = RingHom.id (completedRepRing k G) := by
  ext x : 1
  have h : repRingAugmentationIdeal k G ≤
      (repRingAugmentationIdeal k G).comap (AlgHom.id ℤ (repRing k G)) := (Ideal.comap_id _).ge
  rw [completedRepRingRes_apply, mapₐ_congr (hf₂ := h) (fun s ↦ by simp), mapₐ_id,
    AlgHom.id_apply, RingHom.id_apply]

/-- Restriction is contravariantly functorial. -/
@[simp]
theorem completedRepRingRes_comp (φ : G →* H) (ψ : H →* K) :
    completedRepRingRes k (ψ.comp φ) =
      (completedRepRingRes k φ).comp (completedRepRingRes k ψ) := by
  ext x : 1
  simp only [RingHom.comp_apply, completedRepRingRes_apply, mapₐ_mapₐ]
  exact mapₐ_congr (fun s ↦ by simp) x

/-- **Restriction preserves the virtual dimension**. -/
@[simp]
theorem completedRepRingFinrank_completedRepRingRes (φ : G →* H) (x : completedRepRing k H) :
    completedRepRingFinrank k G (completedRepRingRes k φ x) = completedRepRingFinrank k H x := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ (repRingAugmentationIdeal k H) 1 x)
  rw [completedRepRingFinrank_eq_of_mk_eq hr, ← repRingFinrank_repRingRes φ r]
  refine completedRepRingFinrank_eq_of_mk_eq ?_
  rw [evalₐ_completedRepRingRes, ← hr, Ideal.quotientMap_mk]

/-- **Restriction is continuous.** -/
theorem continuous_completedRepRingRes (φ : G →* H) : Continuous (completedRepRingRes k φ) :=
  (continuous_mapₐ _ _).congr fun x ↦ (completedRepRingRes_apply φ x).symm

variable (k) in
/-- Restriction of completed augmentation ideals `C_H →+ C_G` along `φ : G →* H`. -/
def completedRepRingAugmentationRes (φ : G →* H) :
    completedRepRingAugmentationIdeal k H →+ completedRepRingAugmentationIdeal k G :=
  ((completedRepRingRes k φ).toAddMonoidHom.comp
    (completedRepRingAugmentationIdeal k H).toAddSubgroup.subtype).codRestrict
    (completedRepRingAugmentationIdeal k G).toAddSubgroup fun x ↦
      mem_completedRepRingAugmentationIdeal_iff.2 <|
        (completedRepRingFinrank_completedRepRingRes φ _).trans
          (mem_completedRepRingAugmentationIdeal_iff.1 x.property)

/-- Restriction of completed augmentation ideals is restriction of completed representation
rings. -/
@[simp]
theorem coe_completedRepRingAugmentationRes_apply (φ : G →* H)
    (x : completedRepRingAugmentationIdeal k H) :
    (completedRepRingAugmentationRes k φ x : completedRepRing k G) = completedRepRingRes k φ x :=
  (rfl)

/-- Restriction of completed augmentation ideals is continuous. -/
theorem continuous_completedRepRingAugmentationRes (φ : G →* H) :
    Continuous (completedRepRingAugmentationRes k φ) :=
  ((continuous_completedRepRingRes φ).comp continuous_subtypeVal).subtype_mk _

/-- Restriction of completed augmentation ideals along the identity is the identity. -/
@[simp]
theorem completedRepRingAugmentationRes_id :
    completedRepRingAugmentationRes k (MonoidHom.id G) = AddMonoidHom.id _ := by
  ext x : 2
  simp

/-- Restriction of completed augmentation ideals is contravariantly functorial. -/
@[simp]
theorem completedRepRingAugmentationRes_comp (φ : G →* H) (ψ : H →* K) :
    completedRepRingAugmentationRes k (ψ.comp φ) =
      (completedRepRingAugmentationRes k φ).comp (completedRepRingAugmentationRes k ψ) := by
  ext x : 2
  simp

/-- **The splitting is natural**: restriction is the identity on the virtual dimension. -/
theorem completedRepRingEquivProd_completedRepRingRes (φ : G →* H) (x : completedRepRing k H) :
    completedRepRingEquivProd k G (completedRepRingRes k φ x) =
      Prod.map id (completedRepRingAugmentationRes k φ) (completedRepRingEquivProd k H x) := by
  ext <;> simp

end Restriction

section Finite

variable (k : Type u) (G : Type v) [Field k] [Group G] [NeZero (Nat.card G : k)]

/-- For a finite group of order invertible in `k`, the completed augmentation ideal is the extension
of the augmentation ideal to the completion. -/
theorem completedRepRingAugmentationIdeal_eq_map :
    completedRepRingAugmentationIdeal k G = (repRingAugmentationIdeal k G).map
      (algebraMap (repRing k G) (completedRepRing k G)) :=
  completedRepRingAugmentationIdeal_eq_map_of_fg (fg_repRingAugmentationIdeal k G)

/-- **The completed augmentation ideal is compact**, for a finite group of order invertible in
`k`. -/
instance compactSpace_completedRepRingAugmentationIdeal :
    CompactSpace (completedRepRingAugmentationIdeal k G) := by
  refine isCompact_iff_compactSpace.1 ?_
  have hK (n : ℕ) : (((repRingAugmentationIdeal k G).map
      (Ideal.Quotient.mk (repRingAugmentationIdeal k G ^ n)) : Ideal _) :
        Set (repRing k G ⧸ repRingAugmentationIdeal k G ^ n)).Finite :=
    Set.finite_coe_iff.1 (finite_map_mk_repRingAugmentationIdeal_pow k G n)
  convert isCompact_setOf_forall_evalₐ_mem (fg_repRingAugmentationIdeal k G) hK using 1
  ext x
  exact mem_completedRepRingAugmentationIdeal_iff_forall

end Finite

end TauCeti
