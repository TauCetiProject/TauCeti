/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Induced
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.Topology.Algebra.GroupExtension.FactorSet

/-!
# The Schrödinger representation as a compactly induced representation

Let `B : X × Y → C` be a pairing, `ψ` a character of `C`, and `H(W)` the Heisenberg group of the
symplectic form `ω((x, y), (x', y')) = B x y' - B x' y` on `W = X × Y` in the half-form
convention, with its product topology (`TauCeti.FactorSet.Extension.instTopologicalSpace`). The
Lagrangian `Y` gives the subgroup `H(Y) = {(t, (0, y))}` (`LinearMap.heisenbergLagrangian`) with
the character `ψ_Y(t, (0, y)) = ψ t` (`LinearMap.heisenbergLagrangianCharacter`).

`LinearMap.inducedSchroedingerEquiv` identifies the functions `f` on `H(W)` with
`f (h_Y h) = ψ_Y(h_Y) f h` with functions `φ : X → V`, by `φ u = f (0, (u, 0))`, and right
translation with the Schrödinger representation. Here the covariance is restated for the subgroup
`H(Y)` (`LinearMap.coindV_heisenbergLagrangian`), so that the compact induction
`Representation.compactInduction` of SmoothRepresentationsOfLocalGroups applies, and
`LinearMap.mem_compactInduction_heisenbergLagrangian_iff` shows: when `ψ` is locally constant (as
is every continuous unitary character of a nonarchimedean local field) and `B` is jointly
continuous, `f` lies in the compact induction, that is, it is smooth with compact support modulo
`H(Y)`, exactly when `φ` is locally constant with compact support, that is, `φ ∈ S(X)`.

The two halves are separate statements.
* Smoothness: the operator of `(0, (x, 0))` translates `φ` by `x`, so an open stabilizer makes `φ`
  locally constant. Conversely, for `φ` locally constant with compact support `K`, the tube lemma
  gives a neighbourhood of `0` in which every `x` satisfies `φ (u + x) = φ u` for all `u`, and in
  which every `(t, x, y)` has `ψ (t + B u y + ½ B x y) = 1` for all `u ∈ K`; this neighbourhood
  lies in the stabilizer of `f`.
* Support: `f (t, (x, y)) = ψ (t + ½ B x y) φ x`, so the support of `f` modulo `H(Y)` is the image
  of the support of `φ` under `u ↦ (0, (-u, 0)) H(Y)`, and the coset `g H(Y)` determines the
  `X`-coordinate of `g`, continuously.

## Main definitions

* `LinearMap.heisenbergLagrangian`: the subgroup `H(Y)` of elements `(t, (0, y))`.
* `LinearMap.heisenbergLagrangianCharacter`: the character `(t, (0, y)) ↦ ψ t` of `H(Y)`.
* `LinearMap.inducedSchroedingerSubgroupEquiv`: the induced model for the subgroup `H(Y)`.

## Main results

* `LinearMap.coindV_heisenbergLagrangian`: covariance for `H(Y)` is covariance for
  `LinearMap.heisenbergLagrangianHom`.
* `LinearMap.inducedSchroedingerSubgroupEquiv_coind`: the induced model intertwines right
  translation with the Schrödinger representation.
* `LinearMap.mem_smoothVectors_heisenbergLagrangian_iff`: `f` is smooth exactly when `φ` is
  locally constant, provided `φ` has compact support.
* `LinearMap.isCompact_coindSupport_heisenbergLagrangian_iff`: `f` has compact support modulo
  `H(Y)` exactly when `φ` has compact support.
* `LinearMap.mem_compactInduction_heisenbergLagrangian_iff`: `f` lies in the compact induction
  exactly when `φ ∈ S(X)`.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.2, Lemma 2.2.
-/

public section

noncomputable section

open Multiplicative TauCeti Set Function Filter Topology

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

variable {R X Y C k : Type*} [CommSemiring R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup C] [Module R C] [CommSemiring k]
  [Invertible (2 : R)] (B : X →ₗ[R] Y →ₗ[R] C) (ψ : AddChar C k) (V : Type*)
  [AddCommMonoid V] [Module k V]

/-! ### The Lagrangian subgroup and its character -/

/-- The subgroup `H(Y)` of elements `(t, (0, y))` of the Heisenberg group of `B`, the image of
`LinearMap.heisenbergLagrangianHom`. -/
def heisenbergLagrangian :
    Subgroup (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension :=
  B.heisenbergLagrangianHom.range

/-- `H(Y)` consists of the elements whose `X`-coordinate vanishes. -/
theorem mem_heisenbergLagrangian_iff
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    h ∈ B.heisenbergLagrangian ↔ h.right.toAdd.1 = 0 :=
  B.mem_range_heisenbergLagrangianHom_iff h

/-- The character `(t, (0, y)) ↦ ψ t` of `H(Y)`, acting on `V` by scalars. -/
def heisenbergLagrangianCharacter : Representation k B.heisenbergLagrangian V where
  toFun h := ψ h.val.left.toAdd • LinearMap.id
  map_one' := by ext; simp
  map_mul' h h' := by
    ext v
    simp only [Subgroup.coe_mul, FactorSet.Extension.mul_left, trivialMulDistribMulAction_smul,
      BilinMap.bilinearFactorSet_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      polarizedForm_apply, flip_apply, Multiplicative.ofAdd_smul, ofAdd_sub, toAdd_mul,
      toAdd_smul, toAdd_div, toAdd_ofAdd, id_coe, id_eq, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, mul_apply_eq_comp]
    rw [(B.mem_heisenbergLagrangian_iff _).mp h.property,
      (B.mem_heisenbergLagrangian_iff _).mp h'.property, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, sub_self, smul_zero, add_zero, AddChar.map_add_eq_mul, mul_comm,
      mul_smul]

/-- `(t, (0, y))` acts on `V` by the scalar `ψ t`. -/
@[simp]
theorem heisenbergLagrangianCharacter_apply (h : B.heisenbergLagrangian) (v : V) :
    B.heisenbergLagrangianCharacter ψ V h v = ψ h.val.left.toAdd • v :=
  (rfl)

/-- Covariance under the subgroup `H(Y)` with the character `ψ_Y` is covariance along
`LinearMap.heisenbergLagrangianHom` with the character `AddChar.lagrangianCharacter`. -/
theorem coindV_heisenbergLagrangian :
    Representation.coindV B.heisenbergLagrangian.subtype (B.heisenbergLagrangianCharacter ψ V) =
      Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V) := by
  ext f
  simp only [Representation.mem_coindV]
  refine ⟨fun hf p g ↦ ?_, fun hf h g ↦ ?_⟩
  · simpa using hf ⟨B.heisenbergLagrangianHom p, p, rfl⟩ g
  · obtain ⟨p, hp⟩ := h.property
    simpa [← hp] using hf p g

/-- **The induced model for the subgroup `H(Y)`.** Functions `f` on the Heisenberg group with
`f ((t, (0, y)) h) = ψ t f h` are functions on `X`, by evaluation on the section
`u ↦ (0, (u, 0))`. -/
def inducedSchroedingerSubgroupEquiv :
    Representation.coindV B.heisenbergLagrangian.subtype (B.heisenbergLagrangianCharacter ψ V) ≃ₗ[k]
      (X → V) :=
  (LinearEquiv.ofEq _ _ (B.coindV_heisenbergLagrangian ψ V)).trans
    (B.inducedSchroedingerEquiv ψ V)

/-- The induced model evaluates a covariant function on the section `u ↦ (0, (u, 0))`. -/
@[simp]
theorem inducedSchroedingerSubgroupEquiv_apply
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)) (u : X) :
    B.inducedSchroedingerSubgroupEquiv ψ V f u = f.val ⟨1, ofAdd (u, 0)⟩ := by
  simp [inducedSchroedingerSubgroupEquiv]

/-- A covariant function is `(t, (x, y)) ↦ ψ (t + ½ B x y) φ x` for `φ` its value on the section
`u ↦ (0, (u, 0))`. -/
theorem inducedSchroedingerSubgroupEquiv_eq
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V))
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    f.val h = ψ (h.left.toAdd + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2) •
      B.inducedSchroedingerSubgroupEquiv ψ V f h.right.toAdd.1 := by
  conv_lhs => rw [← (B.inducedSchroedingerSubgroupEquiv ψ V).symm_apply_apply f]
  exact B.inducedSchroedingerEquiv_symm_apply ψ V _ h

/-- **The induced model intertwines right translation with the Schrödinger representation.** -/
theorem inducedSchroedingerSubgroupEquiv_coind
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)) :
    B.inducedSchroedingerSubgroupEquiv ψ V (Representation.coind _ _ h f) =
      B.schroedinger ψ V h (B.inducedSchroedingerSubgroupEquiv ψ V f) :=
  B.inducedSchroedingerEquiv_coind ψ V h
    (LinearEquiv.ofEq _ _ (B.coindV_heisenbergLagrangian ψ V) f)

/-- `h` fixes a covariant function `f` exactly when its Schrödinger operator fixes the function
`φ` on `X` attached to `f`. -/
theorem mem_stabilizer_coind_heisenbergLagrangian_iff
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)) :
    h ∈ (Representation.coind B.heisenbergLagrangian.subtype
        (B.heisenbergLagrangianCharacter ψ V)).stabilizer f ↔
      B.schroedinger ψ V h (B.inducedSchroedingerSubgroupEquiv ψ V f) =
        B.inducedSchroedingerSubgroupEquiv ψ V f := by
  rw [Representation.mem_stabilizer, ← inducedSchroedingerSubgroupEquiv_coind,
    (B.inducedSchroedingerSubgroupEquiv ψ V).injective.eq_iff]

/-- A covariant function vanishes at `h` exactly when the attached function on `X` vanishes at the
`X`-coordinate of `h`. -/
theorem inducedSchroedingerSubgroupEquiv_ne_zero_iff
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V))
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    f.val h ≠ 0 ↔ B.inducedSchroedingerSubgroupEquiv ψ V f h.right.toAdd.1 ≠ 0 := by
  have hunit (c : C) : IsUnit (ψ c) := IsUnit.of_mul_eq_one (ψ (-c)) (by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one])
  rw [inducedSchroedingerSubgroupEquiv_eq, Ne, Ne, (hunit _).smul_eq_zero]

/-- An element with `X`-coordinate `u` lies in the coset of `(0, (u, 0))` modulo `H(Y)`. -/
theorem mk_section_eq_mk_of_right_fst_eq
    {h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension} {u : X}
    (hu : h.right.toAdd.1 = u) :
    QuotientGroup.mk (s := B.heisenbergLagrangian) h =
      QuotientGroup.mk (s := B.heisenbergLagrangian) ⟨1, ofAdd (u, 0)⟩ := by
  rw [QuotientGroup.eq, mem_heisenbergLagrangian_iff, halfForm_mul_eq]
  simp [hu]

/-! ### Smoothness and support -/

variable [TopologicalSpace X] [IsTopologicalAddGroup X] [TopologicalSpace Y] [TopologicalSpace C]

omit [IsTopologicalAddGroup X] in
/-- The section `u ↦ (0, (u, 0))` of the Heisenberg group is continuous. -/
theorem continuous_heisenbergSection :
    Continuous fun u : X ↦
      (⟨1, ofAdd (u, 0)⟩ :
        (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :=
  FactorSet.Extension.isInducing_leftRight.continuous_iff.mpr
    (continuous_const.prodMk (continuous_ofAdd.comp (continuous_id.prodMk continuous_const)))

variable [SeparatelyContinuousMul
  (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension]

variable {B ψ V}

/-- A smooth covariant function is locally constant on the section `u ↦ (0, (u, 0))`: the
operator of `(0, (x, 0))` translates by `x`. -/
theorem isLocallyConstant_of_mem_smoothVectors_heisenbergLagrangian
    {f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)}
    (hf : f ∈ (Representation.coind B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)).smoothVectors) :
    IsLocallyConstant (B.inducedSchroedingerSubgroupEquiv ψ V f) := by
  set φ := B.inducedSchroedingerSubgroupEquiv ψ V f
  have hW := (Representation.mem_smoothVectors_iff.mp hf).preimage
    (continuous_heisenbergSection B)
  have htrans (x : X) (hx : (⟨1, ofAdd (x, 0)⟩ :
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) ∈
      (Representation.coind B.heisenbergLagrangian.subtype
        (B.heisenbergLagrangianCharacter ψ V)).stabilizer f) (u : X) : φ (u + x) = φ u := by
    have := congrFun ((mem_stabilizer_coind_heisenbergLagrangian_iff B ψ V _ f).mp hx) u
    simpa [schroedinger_apply, φ] using this
  refine IsLocallyConstant.iff_exists_open _ |>.mpr fun u ↦
    ⟨(· - u) ⁻¹' _, hW.preimage (continuous_sub_right u), ?_, fun u' hu' ↦ ?_⟩
  · simp only [mem_preimage, sub_self]
    exact Subgroup.one_mem _
  · simpa using htrans _ hu' u

/-- A locally constant function with compact support is invariant under translation by every
`x` close enough to `0`. -/
private theorem eventually_forall_add_eq {φ : X → V} (hφ : IsLocallyConstant φ)
    (hK : IsCompact (support φ)) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ u, φ (u + x) = φ u := by
  -- By the tube lemma, `φ (s x u) = φ u` on `support φ` for `x` near `0`, when `s 0 u = u`.
  have key (s : X → X → X) (hs : Continuous fun z : X × X ↦ s z.1 z.2)
      (hs0 : ∀ u, s 0 u = u) : ∀ᶠ x in 𝓝 (0 : X), ∀ u ∈ support φ, φ (s x u) = φ u :=
    hK.eventually_forall_of_forall_eventually fun u _ ↦
      (((hs.tendsto' (0, u) u (hs0 u)).eventually (hφ.eventually_eq u)).and
        ((continuous_snd.tendsto (0, u)).eventually (hφ.eventually_eq u))).mono
        fun _ hz ↦ hz.1.trans hz.2.symm
  filter_upwards [key (fun x u ↦ u + x) (by fun_prop) fun u ↦ add_zero u,
    key (fun x u ↦ u - x) (by fun_prop) fun u ↦ sub_zero u] with x h₁ h₂ u
  by_cases hu : u ∈ support φ
  · exact h₁ u hu
  rw [notMem_support.mp hu]
  by_contra hne
  have h := h₂ (u + x) hne
  rw [add_sub_cancel_right] at h
  exact hu (by rw [mem_support, h]; exact hne)

/-- The support of a locally constant function is closed. -/
private theorem isClosed_support_of_isLocallyConstant {Z : Type*} [TopologicalSpace Z] {φ : Z → V}
    (hφ : IsLocallyConstant φ) :
    IsClosed (support φ) :=
  (hφ.isOpen_fiber 0).isClosed_compl

variable [ContinuousAdd C] [ContinuousConstSMul R C]

/-- **Compactly supported locally constant functions give smooth vectors.** If `ψ` is locally
constant and `B` is jointly continuous, a covariant function whose restriction `φ` to the section
`u ↦ (0, (u, 0))` is locally constant with compact support is smooth. -/
theorem mem_smoothVectors_heisenbergLagrangian_of_isLocallyConstant (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2)
    {f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)}
    (hφ : IsLocallyConstant (B.inducedSchroedingerSubgroupEquiv ψ V f))
    (hK : HasCompactSupport (B.inducedSchroedingerSubgroupEquiv ψ V f)) :
    f ∈ (Representation.coind B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)).smoothVectors := by
  set φ := B.inducedSchroedingerSubgroupEquiv ψ V f with hφdef
  have hK' : IsCompact (support φ) := by
    rwa [HasCompactSupport, tsupport, (isClosed_support_of_isLocallyConstant hφ).closure_eq] at hK
  -- `ψ` is trivial near `0`.
  have hN : ∀ᶠ c in 𝓝 (0 : C), ψ c = 1 :=
    (hψ.eventually_eq 0).mono fun c hc ↦ hc.trans (AddChar.map_zero_eq_one ψ)
  -- The phase `ψ (t + B u y + ½ B x y)` is trivial for `u ∈ support φ` and `(t, x, y)` near `0`.
  have hphase : ∀ᶠ p in 𝓝 (0 : C × X × Y), ∀ u ∈ support φ,
      ψ (p.1 + B u p.2.2 + ⅟(2 : R) • B p.2.1 p.2.2) = 1 :=
    hK'.eventually_forall_of_forall_eventually fun u _ ↦ by
      have hF : Continuous fun z : (C × X × Y) × X ↦
          z.1.1 + B z.2 z.1.2.2 + ⅟(2 : R) • B z.1.2.1 z.1.2.2 :=
        (continuous_fst.comp continuous_fst).add
          (hB.comp (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp
            continuous_fst))))
          |>.add ((hB.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))).const_smul _)
      exact (hF.tendsto' _ 0 (by simp)).eventually hN
  have htrans : ∀ᶠ p in 𝓝 (0 : C × X × Y), ∀ u, φ (u + p.2.1) = φ u :=
    ((continuous_fst.comp continuous_snd).tendsto' (0 : C × X × Y) 0 rfl).eventually
      (eventually_forall_add_eq hφ hK')
  have hcoord : Continuous fun h :
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension ↦
        (h.left.toAdd, h.right.toAdd.1, h.right.toAdd.2) :=
    (continuous_toAdd.comp FactorSet.Extension.continuous_left).prodMk
      ((continuous_toAdd.comp FactorSet.Extension.continuous_right).fst.prodMk
        (continuous_toAdd.comp FactorSet.Extension.continuous_right).snd)
  refine Representation.mem_smoothVectors_iff.mpr (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_)
  filter_upwards [(hcoord.tendsto' 1 0 (by simp)).eventually (hphase.and htrans)]
    with h ⟨hp, ht⟩
  rw [SetLike.mem_coe, mem_stabilizer_coind_heisenbergLagrangian_iff, ← hφdef]
  funext u
  rw [schroedinger_apply, ht u]
  by_cases hu : u ∈ support φ
  · rw [hp u hu, one_smul]
  · rw [notMem_support.mp hu, smul_zero]

/-- **Smooth vectors of the induced model.** If `ψ` is locally constant and `B` is jointly
continuous, a covariant function whose restriction `φ` to the section `u ↦ (0, (u, 0))` has
compact support is smooth exactly when `φ` is locally constant. -/
theorem mem_smoothVectors_heisenbergLagrangian_iff (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2)
    {f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)}
    (hK : HasCompactSupport (B.inducedSchroedingerSubgroupEquiv ψ V f)) :
    f ∈ (Representation.coind B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)).smoothVectors ↔
      IsLocallyConstant (B.inducedSchroedingerSubgroupEquiv ψ V f) :=
  ⟨isLocallyConstant_of_mem_smoothVectors_heisenbergLagrangian,
    fun hφ ↦ mem_smoothVectors_heisenbergLagrangian_of_isLocallyConstant hψ hB hφ hK⟩

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [TopologicalSpace Y] [TopologicalSpace C]
  [SeparatelyContinuousMul
    (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension]
  [ContinuousAdd C] [ContinuousConstSMul R C] in
/-- The support of a covariant function modulo `H(Y)` is the image of the support of its
restriction `φ` to the section under `u ↦ (0, (-u, 0)) H(Y)`. -/
theorem coindSupport_heisenbergLagrangian
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)) :
    Representation.coindSupport f =
      (fun u : X ↦ QuotientGroup.mk (s := B.heisenbergLagrangian)
        (⟨1, ofAdd (-u, 0)⟩ :
          (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)) ''
        support (B.inducedSchroedingerSubgroupEquiv ψ V f) := by
  rw [Representation.coindSupport_def]
  ext q
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g.right.toAdd.1, (inducedSchroedingerSubgroupEquiv_ne_zero_iff B ψ V f g).mp hg, ?_⟩
    exact (mk_section_eq_mk_of_right_fst_eq B (by simp)).symm
  · rintro ⟨u, hu, rfl⟩
    dsimp only
    rw [← mk_section_eq_mk_of_right_fst_eq B (u := -u)
      (h := (⟨1, ofAdd (u, 0)⟩ :
        (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)⁻¹)
      (by simp)]
    exact ⟨_, (inducedSchroedingerSubgroupEquiv_ne_zero_iff B ψ V f _).mpr (by simpa using hu),
      rfl⟩

omit [SeparatelyContinuousMul
  (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension]
  [ContinuousAdd C] [ContinuousConstSMul R C] in
/-- **Compact support modulo `H(Y)`.** A covariant function has compact support modulo `H(Y)`
exactly when its restriction to the section `u ↦ (0, (u, 0))` has compact support. -/
theorem isCompact_coindSupport_heisenbergLagrangian_iff
    (f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)) :
    IsCompact (Representation.coindSupport f) ↔
      IsCompact (support (B.inducedSchroedingerSubgroupEquiv ψ V f)) := by
  rw [coindSupport_heisenbergLagrangian]
  refine ⟨fun h ↦ ?_, fun h ↦ h.image ((continuous_quotient_mk'.comp
    (continuous_heisenbergSection B)).comp continuous_neg)⟩
  -- The coset `g H(Y)` determines the `X`-coordinate of `g`, continuously.
  have hπ : ∀ a b :
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension,
      QuotientGroup.leftRel B.heisenbergLagrangian a b →
        -a.right.toAdd.1 = -b.right.toAdd.1 := fun a b hab ↦ by
    have := (mem_heisenbergLagrangian_iff B _).mp (QuotientGroup.leftRel_apply.mp hab)
    simp only [FactorSet.Extension.mul_right, FactorSet.Extension.inv_right, toAdd_mul,
      toAdd_inv, Prod.fst_add, Prod.fst_neg] at this
    rw [neg_add_eq_zero.mp this]
  have hc : Continuous (Quotient.lift (s := QuotientGroup.leftRel B.heisenbergLagrangian)
      (fun a :
        (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension ↦
          -a.right.toAdd.1) hπ) :=
    (continuous_toAdd.comp FactorSet.Extension.continuous_right).fst.neg.quotient_lift hπ
  convert h.image hc
  rw [image_image]
  simp

/-- **Compact induction is the Schwartz–Bruhat model.** If `ψ` is locally constant and `B` is
jointly continuous, a covariant function lies in the compact induction from `(H(Y), ψ_Y)`, that is,
it is smooth with compact support modulo `H(Y)`, exactly when its restriction `φ` to the section
`u ↦ (0, (u, 0))` is locally constant with compact support. -/
theorem mem_compactInduction_heisenbergLagrangian_iff (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2)
    {f : Representation.coindV B.heisenbergLagrangian.subtype
      (B.heisenbergLagrangianCharacter ψ V)} :
    f ∈ (B.heisenbergLagrangianCharacter ψ V).compactInduction ↔
      IsLocallyConstant (B.inducedSchroedingerSubgroupEquiv ψ V f) ∧
        HasCompactSupport (B.inducedSchroedingerSubgroupEquiv ψ V f) := by
  rw [Representation.mem_compactInduction_iff, isCompact_coindSupport_heisenbergLagrangian_iff]
  refine ⟨fun ⟨hs, hc⟩ ↦ ?_, fun ⟨hφ, hK⟩ ↦ ?_⟩
  · have hφ := isLocallyConstant_of_mem_smoothVectors_heisenbergLagrangian hs
    refine ⟨hφ, ?_⟩
    rwa [HasCompactSupport, tsupport, (isClosed_support_of_isLocallyConstant hφ).closure_eq]
  · refine ⟨mem_smoothVectors_heisenbergLagrangian_of_isLocallyConstant hψ hB hφ hK, ?_⟩
    rwa [HasCompactSupport, tsupport, (isClosed_support_of_isLocallyConstant hφ).closure_eq] at hK

variable (B ψ V) in
/-- **The compactly induced model of the Schrödinger representation.** If `ψ` is locally constant
and `B` is jointly continuous, restriction to the section `u ↦ (0, (u, 0))` identifies the compact
induction from `(H(Y), ψ_Y)` with the Schwartz–Bruhat space `S(X)` of locally constant compactly
supported functions. -/
def compactInductionSchroedingerEquiv (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2) :
    (B.heisenbergLagrangianCharacter ψ V).compactInduction.toSubmodule ≃ₗ[k]
      LocallyConstant.compactlySupported k X V where
  toFun f :=
    ⟨⟨B.inducedSchroedingerSubgroupEquiv ψ V f.val,
      ((mem_compactInduction_heisenbergLagrangian_iff hψ hB).mp f.property).1⟩,
      LocallyConstant.mem_compactlySupported.mpr
        ((mem_compactInduction_heisenbergLagrangian_iff hψ hB).mp f.property).2⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun φ :=
    ⟨(B.inducedSchroedingerSubgroupEquiv ψ V).symm φ.val,
      (mem_compactInduction_heisenbergLagrangian_iff hψ hB).mpr (by
        simpa using
          ⟨φ.val.isLocallyConstant, LocallyConstant.mem_compactlySupported.mp φ.property⟩)⟩
  left_inv f := by ext1; simp
  right_inv φ := by ext; simp

/-- The compactly induced model is the induced model `LinearMap.inducedSchroedingerSubgroupEquiv`
on the compact induction. -/
theorem coe_compactInductionSchroedingerEquiv (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2)
    (f : (B.heisenbergLagrangianCharacter ψ V).compactInduction.toSubmodule) :
    ⇑(B.compactInductionSchroedingerEquiv ψ V hψ hB f : LocallyConstant X V) =
      B.inducedSchroedingerSubgroupEquiv ψ V f.val :=
  (rfl)

/-- The compactly induced model restricts a covariant function to the section
`u ↦ (0, (u, 0))`. -/
@[simp]
theorem compactInductionSchroedingerEquiv_apply (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2)
    (f : (B.heisenbergLagrangianCharacter ψ V).compactInduction.toSubmodule) (u : X) :
    (B.compactInductionSchroedingerEquiv ψ V hψ hB f : LocallyConstant X V) u =
      f.val.val ⟨1, ofAdd (u, 0)⟩ := by
  rw [coe_compactInductionSchroedingerEquiv, inducedSchroedingerSubgroupEquiv_apply]

/-- **The compactly induced model intertwines.** Right translation on the compact induction from
`(H(Y), ψ_Y)` becomes the Schrödinger representation on `S(X)`. -/
theorem compactInductionSchroedingerEquiv_toRepresentation (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : (B.heisenbergLagrangianCharacter ψ V).compactInduction.toSubmodule) :
    B.compactInductionSchroedingerEquiv ψ V hψ hB
        ((B.heisenbergLagrangianCharacter ψ V).compactInduction.toRepresentation h f) =
      B.schroedingerCompactlySupported ψ V hψ (fun y ↦ hB.comp (continuous_id.prodMk
        continuous_const)) h (B.compactInductionSchroedingerEquiv ψ V hψ hB f) := by
  refine LocallyConstant.compactlySupported.coeFn_injective ?_
  simp only [schroedingerCompactlySupported_apply, coe_compactInductionSchroedingerEquiv,
    ← inducedSchroedingerSubgroupEquiv_coind, Subrepresentation.coe_toRepresentation_apply]

end LinearMap
