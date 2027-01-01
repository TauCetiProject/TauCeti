/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Completed.Basic
public import TauCeti.RepresentationTheory.TrivialKernelExtension.Continuous.Basic
import Mathlib.RingTheory.Ideal.Quotient.Index
import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Completed.ContinuousCocycle
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# The universal continuous extension with trivial action on the kernel

Let `R` be a noetherian ring, complete for the `I`-adic topology of an ideal `I` with `R ⧸ I`
finite, for instance `ℤ_p` with `I = (p)`. Let `Γ` be a topological group, for instance a profinite
group, `H` a subgroup, and `M` a finitely generated `R`-module with a continuous action of `Γ`.
Following Feng, Galatius and Venkatesh, this file shows that, when the completed relative homology
`H₁(Γ, H; M)^` (`TauCeti.CompletedRelativeBarH1 I H M`) is a finitely generated `R`-module, the
extension

`M × H₁(Γ, H; M)^ ⟶ M`, with action `g • (m, t) = (g • m, t + [g] ⊗ m)` and section `m ↦ (m, 0)`,

is an initial object of the category `TauCeti.ContinuousSectionedExtension I H M` of continuous
extensions of `M` with trivial action on the kernel and a section over `H`. If `H₀(H; M)` and
`H₁(H; M)` vanish, it is also initial among the continuous extensions without a chosen section.

There are two points. First, modulo each `Iⁿ` the cocycle of a continuous extension `E` with kernel
`T` vanishes on an open normal subgroup, so it extends to a continuous linear map
`H₁(Γ, H; M)^ → T`, the classifying map of `E`. Second, the topology of the completed
homology is defined as an inverse limit, whereas continuity of an extension refers to the `I`-adic
topology of its middle term. The two topologies agree because the completed homology is finitely
generated (`TauCeti.CompletedRelativeBarH1.topology_eq_adicModuleTopology`). Finite generation is
also necessary for the extension to be continuous.

More generally, a continuous extension is initial as soon as its classifying map is bijective, and
over a compact group only then.

## Main definitions

* `TauCeti.ContinuousSectionedExtension.classifyingMap E`: the continuous linear map
  `H₁(Γ, H; M)^ → T` attached to a continuous extension with kernel `T`.
* `TauCeti.SectionedExtension.completedUniversal I H M`: the extension `M × H₁(Γ, H; M)^ ⟶ M`.
* `TauCeti.ContinuousSectionedExtension.universal`: the same extension as an object of the category
  of continuous extensions.

## Main results

* `TauCeti.SectionedExtension.isContinuous_completedUniversal_iff`: when it is continuous.
* `TauCeti.ContinuousSectionedExtension.isInitialOfBijective`,
  `TauCeti.ContinuousSectionedExtension.nonempty_isInitial_iff`: a continuous extension with
  bijective classifying map is initial, and conversely if `Γ` is compact.
* `TauCeti.ContinuousSectionedExtension.existsUnique_comp_cocycleLift_eq`: a linear map from
  `H₁(Γ, H; M)` to a finitely generated module which is jointly continuous on the classes `[g] ⊗ m`
  factors uniquely through the classifying map of an initial extension.
* `TauCeti.ContinuousSectionedExtension.universalIsInitial`: the universal extension is initial
  among the continuous extensions with a section over `H`.
* `TauCeti.ContinuousSectionedExtension.hasInitial_iff_finite_completedRelativeBarH1`: if `Γ` is
  compact, an initial extension exists if and only if `H₁(Γ, H; M)^` is finitely generated.
* `TauCeti.ContinuousSectionedExtension.universalForgetIsInitial`: it is initial among all
  continuous extensions if `H₀(H; M) = 0` and `H₁(H; M) = 0`.
* `TauCeti.SectionedExtension.isSplitOver_top_completedUniversal_iff`: if `H₀(H; M) = 0`, it splits
  `Γ`-equivariantly only if `H₁(Γ, H; M)^ = 0`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §7.4.
-/

public noncomputable section

universe u v w

open CategoryTheory Limits

namespace TauCeti

open TrivialKernelExtension

/-! ### The classifying map of a continuous extension -/

namespace ContinuousSectionedExtension

open SectionedExtension

variable {R : Type u} {Γ : Type v} [CommRing R] [Group Γ] [TopologicalSpace Γ] {I : Ideal R}
  {H : Subgroup Γ} {M : Rep.{w} R Γ} [IsNoetherianRing R] [IsAdicComplete I R]

private lemma exists_classifyingMap (E : ContinuousSectionedExtension I H M) :
    letI := I.adicModuleTopology (ker E.obj.toTrivialKernelExtension)
    ∃ f : CompletedRelativeBarH1 I H M →L[R] ker E.obj.toTrivialKernelExtension,
      ∀ x, f (.of I H M x) = E.obj.cocycleLift x := by
  let := I.adicModuleTopology (ker E.obj.toTrivialKernelExtension)
  have := SectionedExtension.isContinuous.finite_ker E.property
  have := IsAdicComplete.of_finite I (ker E.obj.toTrivialKernelExtension)
  refine CompletedRelativeBarH1.exists_continuousLinearMap_apply_of_eq _ rfl fun n ↦ ?_
  simpa using
    SectionedExtension.isContinuous.exists_openNormalSubgroup_cocycle_mem E.property n

/-- **The classifying map of a continuous extension** `E` with kernel `T` and a section over `H`:
the linear map `H₁(Γ, H; M)^ → T`, continuous for the `I`-adic topology of `T`
(`continuous_classifyingMap`), which sends `[g] ⊗ m` to the cocycle
`α(g, m) = g • s m - s (g • m)`. -/
def classifyingMap (E : ContinuousSectionedExtension I H M) :
    CompletedRelativeBarH1 I H M →ₗ[R] ker E.obj.toTrivialKernelExtension :=
  letI := I.adicModuleTopology (ker E.obj.toTrivialKernelExtension)
  (exists_classifyingMap E).choose.toLinearMap

/-- The classifying map of a continuous extension is continuous for the `I`-adic topology of the
kernel. -/
lemma continuous_classifyingMap (E : ContinuousSectionedExtension I H M) :
    letI := I.adicModuleTopology (ker E.obj.toTrivialKernelExtension)
    Continuous E.classifyingMap :=
  letI := I.adicModuleTopology (ker E.obj.toTrivialKernelExtension)
  (exists_classifyingMap E).choose.continuous

/-- On the homology of the abstract groups, the classifying map of a continuous extension is that
of the underlying extension. -/
@[simp]
lemma classifyingMap_of (E : ContinuousSectionedExtension I H M) (x : RelativeBarH1 H M) :
    E.classifyingMap (.of I H M x) = E.obj.cocycleLift x :=
  (exists_classifyingMap E).choose_spec x

/-- A continuous linear map out of the completed relative homology which sends `[g] ⊗ m` to the
cocycle of `E` is the classifying map of `E`. -/
lemma eq_classifyingMap (E : ContinuousSectionedExtension I H M)
    {f : CompletedRelativeBarH1 I H M →ₗ[R] ker E.obj.toTrivialKernelExtension}
    (hf : letI := I.adicModuleTopology (ker E.obj.toTrivialKernelExtension); Continuous f)
    (h : ∀ g m, f (.of I H M (RelativeBarH1.mk H M g m)) = E.obj.cocycle g m) :
    f = E.classifyingMap := by
  let := I.adicModuleTopology (ker E.obj.toTrivialKernelExtension)
  have := SectionedExtension.isContinuous.finite_ker E.property
  have := IsAdicComplete.of_finite I (ker E.obj.toTrivialKernelExtension)
  have := I.t2Space_adicModuleTopology (M := ker E.obj.toTrivialKernelExtension)
  exact congrArg ContinuousLinearMap.toLinearMap <|
    CompletedRelativeBarH1.continuousLinearMap_ext (f := ⟨f, hf⟩)
      (f' := ⟨E.classifyingMap, E.continuous_classifyingMap⟩) fun g m ↦ (h g m).trans <| by
        rw [ContinuousLinearMap.coe_mk', classifyingMap_of, SectionedExtension.cocycleLift_mk]

/-- The kernel map of a morphism of continuous extensions carries one classifying map to the
other. -/
@[simp]
lemma kerMap_comp_classifyingMap {E E' : ContinuousSectionedExtension I H M} (f : E ⟶ E') :
    kerMap f.hom.toHom ∘ₗ E.classifyingMap = E'.classifyingMap :=
  letI := I.adicModuleTopology (ker E.obj.toTrivialKernelExtension)
  letI := I.adicModuleTopology (ker E'.obj.toTrivialKernelExtension)
  eq_classifyingMap E'
    (((kerMap f.hom.toHom).continuous_adicModuleTopology I).comp E.continuous_classifyingMap)
    fun g m ↦ by simp

/-- **A continuous extension with bijective classifying map is initial** among the continuous
extensions of `M` with trivial action on the kernel and a section over `H`. See
`nonempty_isInitial_iff` for the converse. -/
def isInitialOfBijective {E : ContinuousSectionedExtension I H M}
    (h : Function.Bijective E.classifyingMap) : IsInitial E :=
  .ofUniqueHom (fun E' ↦ ObjectProperty.homMk <| homOfKerMap
      (E'.classifyingMap ∘ₗ (LinearEquiv.ofBijective _ h).symm.toLinearMap) fun g m ↦ by
        rw [← cocycleLift_mk, ← cocycleLift_mk, ← classifyingMap_of, ← classifyingMap_of,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.ofBijective_symm_apply_apply])
    fun E' f ↦ ObjectProperty.hom_ext _ <| hom_ext_kerMap <| by
      rw [ObjectProperty.homMk_hom, kerMap_homOfKerMap, ← kerMap_comp_classifyingMap f,
        LinearEquiv.eq_comp_toLinearMap_symm]
      exact congrArg _ (LinearMap.ext fun x ↦ LinearEquiv.ofBijective_apply _ x)

/-- If the classifying map `H₁(Γ, H; M)^ → T` of a continuous extension is injective, then the
completed relative homology is finitely generated. -/
lemma finite_completedRelativeBarH1 {E : ContinuousSectionedExtension I H M}
    (h : Function.Injective E.classifyingMap) :
    Module.Finite R (CompletedRelativeBarH1 I H M) :=
  have := SectionedExtension.isContinuous.finite_ker E.property
  .of_injective E.classifyingMap h

omit [IsNoetherianRing R] [IsAdicComplete I R] in
/-- **An initial continuous extension classifies continuous cocycles**: if `E` is initial and `φ` is
a linear map from `H₁(Γ, H; M)` to a finitely generated module `T'` for which `φ ([g] ⊗ m)` is
jointly continuous in `g` and `m`, then `φ` factors uniquely through the classifying map
`H₁(Γ, H; M) → T`, where `T` is the kernel of `E`. -/
theorem existsUnique_comp_cocycleLift_eq {E : ContinuousSectionedExtension I H M}
    (hE : IsInitial E) {T' : Type w} [AddCommGroup T'] [Module R T'] [Module.Finite R T']
    (φ : RelativeBarH1 H M →ₗ[R] T')
    (hφ : letI := I.adicModuleTopology M.V; letI := I.adicModuleTopology T'
      Continuous fun p : Γ × M.V ↦ φ (RelativeBarH1.mk H M p.1 p.2)) :
    ∃! ψ : ker E.obj.toTrivialKernelExtension →ₗ[R] T', ψ ∘ₗ E.obj.cocycleLift = φ := by
  have hα := RelativeBarH1.comp_mk_mul_apply φ
  have hH (h : Γ) (hh : h ∈ H) := RelativeBarH1.comp_mk_eq_zero_of_mem φ hh
  let E' : ContinuousSectionedExtension I H M := ⟨ofCocycle _ hα hH,
    (isContinuous_ofCocycle_iff _ _).2
      ⟨(isContinuous_iff_continuous_cocycle.1 E.property).1, ‹_›, hφ⟩⟩
  let e : ker E'.obj.toTrivialKernelExtension ≃ₗ[R] T' := ofCocycleKerEquiv hα hH
  have he (g : Γ) (m : M.V) : e (E'.obj.cocycle g m) = φ (RelativeBarH1.mk H M g m) :=
    ofCocycleKerEquiv_cocycle hα hH g m
  refine ⟨e.toLinearMap ∘ₗ kerMap (hE.to E').hom.toHom, ?_, fun ψ hψ ↦ ?_⟩
  · refine RelativeBarH1.hom_ext fun g ↦ LinearMap.ext fun m ↦ ?_
    simp [he]
  · have hψ' (g : Γ) (m : M.V) : ψ (E.obj.cocycle g m) = φ (RelativeBarH1.mk H M g m) := by
      rw [← hψ, LinearMap.comp_apply, cocycleLift_mk]
    let F : E ⟶ E' := ObjectProperty.homMk <| homOfKerMap (e.symm.toLinearMap ∘ₗ ψ) fun g m ↦
      e.symm_apply_eq.2 ((hψ' g m).trans (he g m).symm)
    rw [hE.hom_ext (hE.to E') F, ObjectProperty.homMk_hom, kerMap_homOfKerMap,
      ← LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.id_comp]

end ContinuousSectionedExtension

/-! ### The universal extension -/

section Universal

variable {R : Type u} {Γ : Type w} [CommRing R] [Group Γ] [TopologicalSpace Γ] (I : Ideal R)
  (H : Subgroup Γ) (M : Rep.{w} R Γ)

namespace SectionedExtension

/-- **The extension of `M` by the completed relative homology**: the projection
`M × H₁(Γ, H; M)^ ⟶ M`, where `g` acts by `(m, t) ↦ (g • m, t + [g] ⊗ m)`, with the section
`m ↦ (m, 0)`. -/
@[expose] def completedUniversal : SectionedExtension R H M :=
  ofCocycle (fun g ↦ CompletedRelativeBarH1.of I H M ∘ₗ RelativeBarH1.mk H M g)
    (RelativeBarH1.comp_mk_mul_apply _) fun _ ↦ RelativeBarH1.comp_mk_eq_zero_of_mem _

@[simp]
lemma completedUniversal_left_ρ_apply (g : Γ) (x : M.V × CompletedRelativeBarH1 I H M) :
    (completedUniversal I H M).left.ρ g x =
      ((M.ρ g x.1, x.2 + .of I H M (RelativeBarH1.mk H M g x.1)) :
        M.V × CompletedRelativeBarH1 I H M) :=
  ofCocycle_left_ρ_apply _ _ g x

-- The `simp` normal form writes the source and target of the projection as `left` and `M`.
@[simp]
lemma completedUniversal_hom_apply (x : M.V × CompletedRelativeBarH1 I H M) :
    (Rep.Hom.hom (A := (completedUniversal I H M).left) (B := M) (completedUniversal I H M).hom) x =
      x.1 :=
  ofCocycle_hom_apply _ _ x

@[simp]
lemma completedUniversal_s_apply (m : M.V) :
    (completedUniversal I H M).s m = ((m, 0) : M.V × CompletedRelativeBarH1 I H M) :=
  ofCocycle_s_apply _ _ m

/-- The kernel of the extension `M × H₁(Γ, H; M)^ ⟶ M`, the vectors `(0, t)`, is
`H₁(Γ, H; M)^`. -/
def completedUniversalKerEquiv :
    ker (completedUniversal I H M).toTrivialKernelExtension ≃ₗ[R] CompletedRelativeBarH1 I H M :=
  ofCocycleKerEquiv _ _

lemma completedUniversalKerEquiv_apply
    (x : ker (completedUniversal I H M).toTrivialKernelExtension) :
    completedUniversalKerEquiv I H M x = (x.val : M.V × CompletedRelativeBarH1 I H M).2 :=
  ofCocycleKerEquiv_apply _ _ x

@[simp]
lemma coe_completedUniversalKerEquiv_symm_apply (t : CompletedRelativeBarH1 I H M) :
    (((completedUniversalKerEquiv I H M).symm t).val : M.V × CompletedRelativeBarH1 I H M) =
      (0, t) :=
  coe_ofCocycleKerEquiv_symm_apply _ _ t

/-- The cocycle of the extension `M × H₁(Γ, H; M)^ ⟶ M` is `α(g, m) = [g] ⊗ m`. -/
@[simp]
lemma completedUniversalKerEquiv_cocycle (g : Γ) (m : M.V) :
    completedUniversalKerEquiv I H M ((completedUniversal I H M).cocycle g m) =
      .of I H M (RelativeBarH1.mk H M g m) :=
  ofCocycleKerEquiv_cocycle _ _ g m

/-- **The extension by the completed homology splits only if its kernel is zero**: if
`H₀(H; M) = 0`, the extension `M × H₁(Γ, H; M)^ ⟶ M` has a `Γ`-equivariant section if and only if
`H₁(Γ, H; M)^ = 0`. -/
theorem isSplitOver_top_completedUniversal_iff
    (h₀ : Subsingleton (Representation.Coinvariants (M.ρ.comp H.subtype))) :
    IsSplitOver ⊤ (completedUniversal I H M).toTrivialKernelExtension ↔
      Subsingleton (CompletedRelativeBarH1 I H M) := by
  rw [isSplitOver_top_iff_cocycle_eq_zero h₀]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- The identity and zero are continuous and agree on the classes `[g] ⊗ m`.
    have h' : ContinuousLinearMap.id R (CompletedRelativeBarH1 I H M) = 0 :=
      CompletedRelativeBarH1.continuousLinearMap_ext fun g m ↦ by
        simp [← completedUniversalKerEquiv_cocycle, h]
    exact subsingleton_of_forall_eq 0 (DFunLike.congr_fun h')
  · ext g m : 2
    exact (completedUniversalKerEquiv I H M).injective (Subsingleton.elim _ _)

variable {I H M}

/-- **Continuity of the extension by the completed homology.** If the rings `R ⧸ Iⁿ` are finite,
the extension `M × H₁(Γ, H; M)^ ⟶ M` is continuous if and only if `M` is a continuous representation
on a finitely generated module and `H₁(Γ, H; M)^` is a finitely generated `R`-module. -/
theorem isContinuous_completedUniversal_iff [SeparatelyContinuousMul Γ]
    [∀ n : ℕ, Finite (R ⧸ I ^ n)] :
    isContinuous I (completedUniversal I H M) ↔
      finiteAdicRepresentations I M ∧ Module.Finite R (CompletedRelativeBarH1 I H M) := by
  refine (isContinuous_ofCocycle_iff _ _).trans <| and_congr_right fun _ ↦
    ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  let := I.adicModuleTopology M.V
  rw [← CompletedRelativeBarH1.topology_eq_adicModuleTopology H M]
  exact CompletedRelativeBarH1.continuous_of_mk le_rfl

end SectionedExtension

namespace ContinuousSectionedExtension

open SectionedExtension

variable {I H M} [IsNoetherianRing R] [Finite (R ⧸ I)]
  [Module.Finite R (CompletedRelativeBarH1 I H M)]

/-- The kernel map of a morphism from the extension `M × H₁(Γ, H; M)^ ⟶ M` to a continuous extension
is the classifying map of the latter, read through `completedUniversalKerEquiv`. -/
lemma kerMap_eq_classifyingMap_comp [IsAdicComplete I R] {E : ContinuousSectionedExtension I H M}
    (f : completedUniversal I H M ⟶ E.obj) :
    kerMap f.toHom = E.classifyingMap ∘ₗ (completedUniversalKerEquiv I H M).toLinearMap := by
  have := Ideal.finite_quotient_pow I.fg_of_isNoetherianRing
  rw [← eq_classifyingMap E
      (f := kerMap f.toHom ∘ₗ (completedUniversalKerEquiv I H M).symm.toLinearMap) ?_
      fun g m ↦ ?_, LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id]
  · exact CompletedRelativeBarH1.continuous_adicModuleTopology _
  · rw [← completedUniversalKerEquiv_cocycle, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, kerMap_cocycle]

variable [SeparatelyContinuousMul Γ]

/-- **The universal continuous extension** of a continuous representation `M` on a finitely
generated module, when `H₁(Γ, H; M)^` is finitely generated: the extension `M × H₁(Γ, H; M)^ ⟶ M`
with action `g • (m, t) = (g • m, t + [g] ⊗ m)` and section `m ↦ (m, 0)`. If `R` is `I`-adically
complete, it is initial (`universalIsInitial`). -/
@[expose, simps]
def universal (hM : finiteAdicRepresentations I M) : ContinuousSectionedExtension I H M where
  obj := completedUniversal I H M
  property := by
    have := Ideal.finite_quotient_pow I.fg_of_isNoetherianRing
    exact isContinuous_completedUniversal_iff.2 ⟨hM, ‹_›⟩

/-- **The universal continuous extension is initial** among the continuous extensions of `M` with
trivial action on the kernel and a section over `H`: the unique morphism to `E` is the identity on
`M` and the classifying map `H₁(Γ, H; M)^ → T` on kernels. -/
def universalIsInitial [IsAdicComplete I R] (hM : finiteAdicRepresentations I M) :
    IsInitial (universal (H := H) hM) :=
  isInitialOfBijective <| by
    -- The target `(universal hM).obj` of the identity is `completedUniversal I H M` by
    -- `universal_obj`.
    have h : LinearMap.id = (universal hM).classifyingMap ∘ₗ
        (completedUniversalKerEquiv I H M).toLinearMap :=
      (kerMap_id _).symm.trans <| (congrArg kerMap (id_toHom _)).symm.trans <|
        kerMap_eq_classifyingMap_comp (E := universal hM) (𝟙 (completedUniversal I H M))
    refine (Function.Bijective.of_comp_iff _ (completedUniversalKerEquiv I H M).bijective).1 ?_
    rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp, ← h]
    exact Function.bijective_id

end ContinuousSectionedExtension

end Universal

/-! ### Initial continuous extensions -/

namespace ContinuousSectionedExtension

open SectionedExtension

variable {R : Type u} {Γ : Type w} [CommRing R] [Group Γ] [TopologicalSpace Γ] {I : Ideal R}
  {H : Subgroup Γ} {M : Rep.{w} R Γ} [IsNoetherianRing R] [IsAdicComplete I R]

/-- **Initial continuous extensions**: over a compact group, a continuous extension is initial among
the continuous extensions of `M` with trivial action on the kernel and a section over `H` if and
only if its classifying map `H₁(Γ, H; M)^ → T` is bijective. -/
theorem nonempty_isInitial_iff [CompactSpace Γ] [SeparatelyContinuousMul Γ]
    {E : ContinuousSectionedExtension I H M} :
    Nonempty (IsInitial E) ↔ Function.Bijective E.classifyingMap := by
  refine ⟨fun ⟨hE⟩ ↦ ⟨?_, ?_⟩, fun h ↦ ⟨isInitialOfBijective h⟩⟩
  · -- Every projection to a level factors through the kernel of `E`.
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ CompletedRelativeBarH1.ext fun U n ↦ ?_
    let L := RelativeBarH1.Level (I ^ n) U.toSubgroup H M
    have := (isContinuous_iff_continuous_cocycle.1 E.property).1.finite
    let := I.adicModuleTopology M.V
    let := I.adicModuleTopology (ker E.obj.toTrivialKernelExtension)
    let := I.adicModuleTopology L
    have := IsAdicComplete.of_finite I L
    have := I.t2Space_adicModuleTopology (M := L)
    have hproj := CompletedRelativeBarH1.isLocallyConstant_proj (I := I) (H := H) (M := M) U n
    obtain ⟨ψ, hψ, -⟩ := existsUnique_comp_cocycleLift_eq hE
      (RelativeBarH1.toLevel (I ^ n) U.toSubgroup H M) <|
        (hproj.continuous.comp
          (CompletedRelativeBarH1.continuous_of_mk (H := H) (M := M) le_rfl)).congr fun p ↦
            CompletedRelativeBarH1.proj_of U n _
    have h : (⟨ψ ∘ₗ E.classifyingMap, (ψ.continuous_adicModuleTopology I).comp
        E.continuous_classifyingMap⟩ : CompletedRelativeBarH1 I H M →L[R] L) =
          ⟨CompletedRelativeBarH1.proj I H M U n, hproj.continuous⟩ :=
      CompletedRelativeBarH1.continuousLinearMap_ext fun g m ↦
        (congrArg ψ (classifyingMap_of E _)).trans <|
          (LinearMap.congr_fun hψ _).trans (CompletedRelativeBarH1.proj_of U n _).symm
    have hx' := DFunLike.congr_fun h x
    simpa [hx] using hx'.symm
  · -- The projection of the kernel of `E` onto the cokernel of the classifying map is zero.
    have := isContinuous.finite_ker E.property
    let Q := ker E.obj.toTrivialKernelExtension ⧸ E.classifyingMap.range
    have h := (existsUnique_comp_cocycleLift_eq hE (T' := Q) 0 (by
      let := I.adicModuleTopology M.V
      let := I.adicModuleTopology Q
      exact continuous_const)).unique
        (y₁ := E.classifyingMap.range.mkQ) (y₂ := 0) (LinearMap.ext fun y ↦ by
          rw [LinearMap.comp_apply, ← classifyingMap_of]
          exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)) rfl
    rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ E.classifyingMap.range, h, LinearMap.ker_zero]

/-- **Existence of a universal continuous extension**: over a compact group, and for a continuous
representation `M` on a finitely generated module, there is an initial continuous extension of `M`
with a section over `H` if and only if `H₁(Γ, H; M)^` is a finitely generated `R`-module. -/
theorem hasInitial_iff_finite_completedRelativeBarH1 [Finite (R ⧸ I)] [CompactSpace Γ]
    [SeparatelyContinuousMul Γ] (hM : finiteAdicRepresentations I M) :
    HasInitial (ContinuousSectionedExtension I H M) ↔
      Module.Finite R (CompletedRelativeBarH1 I H M) :=
  ⟨fun _ ↦ finite_completedRelativeBarH1 (nonempty_isInitial_iff.1 ⟨initialIsInitial⟩).1,
    fun _ ↦ (universalIsInitial hM).hasInitial⟩

end ContinuousSectionedExtension

/-! ### Extensions without a chosen section -/

namespace ContinuousSectionedExtension

variable {R Γ : Type u} [CommRing R] [Group Γ] [TopologicalSpace Γ] {I : Ideal R} {H : Subgroup Γ}
  {M : Rep.{u} R Γ} [IsNoetherianRing R] [IsAdicComplete I R] [Finite (R ⧸ I)]
  [SeparatelyContinuousMul Γ] [Module.Finite R (CompletedRelativeBarH1 I H M)]

/-- If `H₀(H; M) = 0` and `H₁(H; M) = 0`, for the homology of the abstract group `H`, the universal
continuous extension is initial among all continuous extensions of `M` with trivial action on the
kernel, without reference to a section. Both hypotheses hold for the subgroup generated by an
element acting by a scalar `r` with `r - 1` a unit, by
`Representation.subsingleton_coinvariants_zpowers_of_smul_eq` and
`TauCeti.groupHomology.isZero_res_zpowers_of_smul_eq`. -/
def universalForgetIsInitial (hM : finiteAdicRepresentations I M)
    (h₀ : Subsingleton (Representation.Coinvariants (M.ρ.comp H.subtype)))
    (h₁ : IsZero (groupHomology (Rep.res H.subtype M) 1)) :
    IsInitial ((forget I H M).obj (universal hM)) :=
  have := isEquivalence_forget I h₀ h₁
  (universalIsInitial hM).isInitialObj (forget I H M)

end ContinuousSectionedExtension

end TauCeti
