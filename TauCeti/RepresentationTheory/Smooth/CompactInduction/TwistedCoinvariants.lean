/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Smooth.Induction.Invariants
import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport
import TauCeti.Topology.ContinuousMap.CocompactMap
import TauCeti.Topology.LocallyConstant.CompactSupport.Comap

/-!
# Twisted coinvariants of test functions are compactly induced

Let `G` be a locally profinite group, `H` a closed commutative subgroup, `k` a field in which every
compact open subgroup of `H` has invertible pro-order (`TauCeti.HasUnitProOrder`; for instance any
field of characteristic zero), `θ` a smooth character of `H` with values in `k`, and `μ` a nonzero
`k`-valued Haar measure on `H`. The **`θ`-twisted coinvariants** of the test functions under left
translation by `H`,

`C_c^∞(G, k)_{H, θ} = C_c^∞(G, k) / span {x ↦ f(h x) - θ(h) f(x)}`,

form a representation of `G` by right translation (`TauCeti.twistedCoinvariants θ`). The
**twisted integral**

`W f (g) = ∫_H θ(u)⁻¹ f(u g) dμ(u)`

(`TauCeti.twistedIntegral`) satisfies `W f (h g) = θ(h) W f (g)`, is smooth and has compact
support modulo `H`, so it is a `G`-map to the compact induction `c-Ind_H^G θ`. It vanishes on the
twisted span, and the induced map is an isomorphism (`TauCeti.twistedCoinvariantsEquiv`).

For `G = GL₂(F)`, `H` the upper unipotent subgroup and `θ` coming from any continuous additive
character `e`, this gives `TauCeti.whittakerUnitEquiv`. For nontrivial `e` the quotient is the unit
of Dor's exotic tensor product (Construction 3.10); that unit property is Dor's result and is not
proved here.

The proof fixes a compact open subgroup `K` under which a given test function is right invariant.
Right `K`-invariant test functions are combinations of indicators of cosets `x K`. Modulo the
twisted span, the indicator of `h x K` (`h ∈ H`) is `θ(h)⁻¹` times that of `x K`, and the
indicator of `x K` lies in the twisted span as soon as `θ` is nontrivial on the stabilizer
`H ∩ x K x⁻¹`. Otherwise its twisted integral at `x` is the volume `μ(H ∩ x K x⁻¹)`, which is
nonzero. Comparing values at representatives of the double cosets `H \ G / K` then gives both
injectivity and surjectivity.

## Main definitions

* `TauCeti.twistedCoinvariantsKer θ`: the span of the functions `x ↦ f(h x) - θ(h) f(x)`, a
  subrepresentation of the right regular representation.
* `TauCeti.twistedCoinvariants θ`: the quotient representation `C_c^∞(G, k)_{H, θ}`.
* `TauCeti.twistedIntegrand θ hH hθ f g`: the test function `u ↦ θ(u)⁻¹ f(u g)` on `H`.
* `TauCeti.twistedIntegral θ hH hθ μ`: the twisted integral, an intertwining map to
  `c-Ind_H^G θ`.
* `TauCeti.twistedCoinvariantsEquiv θ hH hθ μ hk hμ`: the isomorphism
  `C_c^∞(G, k)_{H, θ} ≃ c-Ind_H^G θ`.

## Main results

* `TauCeti.twistedIntegral_apply`: `W f (g) = ∫_H θ(u)⁻¹ f(u g) dμ(u)`.
* `TauCeti.ker_twistedIntegral`: the kernel of the twisted integral is the twisted span.
* `TauCeti.twistedIntegral_surjective`: the twisted integral is surjective.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group GL(n, F) where F is a
  non-archimedean local field*, Russian Math. Surveys 31:3 (1976), Ch. I, §2.
* Gal Dor, *Exotic Monoidal Structures and Abstractly Automorphic Representations for GL(2)*,
  Forum of Mathematics, Pi 11 (2023), e20, Construction 3.10 and Remark 3.11.
-/

public section

noncomputable section

open LocallyConstant Representation

namespace TauCeti

section Span

variable {k G : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {H : Subgroup G} (θ : H →* kˣ)

/-- The subrepresentation of the right regular representation on `C_c^∞(G, k)` spanned by the
functions `x ↦ f(h x) - θ(h) f(x)` for `h ∈ H` and `f ∈ C_c^∞(G, k)`: Mathlib's coinvariant kernel
(`Representation.Coinvariants.ker`) of the twist by `θ` of left translation by `H`,
`(h · f)(x) = θ(h) f(h⁻¹ x)`. It is stable under right translation, which commutes with left
translation. -/
def twistedCoinvariantsKer : Subrepresentation (compactlySupportedRightRep k G k) where
  toSubmodule := Coinvariants.ker (charTwist θ ((compactlySupportedRep k G G k).comp H.subtype))
  apply_mem_toSubmodule g f hf :=
    coinvariantsKer_map_le _ id (compactlySupportedRightRep k G k g)
      (fun h f ↦ by simp [compactlySupportedRightRep_compactlySupportedRep])
      ⟨f, hf, rfl⟩

/-- The generator `θ(h) f(h⁻¹ x) - f(x)` of `TauCeti.twistedCoinvariantsKer θ` is `θ(h)` times
`f(h⁻¹ x) - θ(h)⁻¹ f(x)`. -/
private theorem charTwist_compactlySupportedRep_sub_eq_smul (h : H)
    (f : compactlySupported k G k) :
    charTwist θ ((compactlySupportedRep k G G k).comp H.subtype) h f - f =
      (θ h : k) • (compactlySupportedRep k G G k (h : G) f - (θ h : k)⁻¹ • f) := by
  rw [charTwist_apply_apply, MonoidHom.comp_apply, Subgroup.subtype_apply, smul_sub, smul_smul,
    mul_inv_cancel₀ (θ h).ne_zero, one_smul]

/-- Translating on the left by `h ∈ H` multiplies by `θ(h)⁻¹` modulo
`TauCeti.twistedCoinvariantsKer θ`: `f(h⁻¹ x) - θ(h)⁻¹ f(x)` lies in it. -/
theorem compactlySupportedRep_sub_smul_mem_twistedCoinvariantsKer (h : H)
    (f : compactlySupported k G k) :
    compactlySupportedRep k G G k (h : G) f - (θ h : k)⁻¹ • f ∈
      (twistedCoinvariantsKer θ).toSubmodule := by
  have e := congrArg ((θ h : k)⁻¹ • ·) (charTwist_compactlySupportedRep_sub_eq_smul θ h f)
  rw [smul_smul, inv_mul_cancel₀ (θ h).ne_zero, one_smul] at e
  rw [← e]
  exact Submodule.smul_mem _ _ (Coinvariants.sub_mem_ker _ _)

/-- The functions `x ↦ f(h x) - θ(h) f(x)` lie in `TauCeti.twistedCoinvariantsKer θ`. -/
theorem compactlySupportedRep_inv_sub_smul_mem_twistedCoinvariantsKer (h : H)
    (f : compactlySupported k G k) :
    compactlySupportedRep k G G k (h : G)⁻¹ f - (θ h : k) • f ∈
      (twistedCoinvariantsKer θ).toSubmodule := by
  simpa using compactlySupportedRep_sub_smul_mem_twistedCoinvariantsKer θ h⁻¹ f

/-- The underlying submodule of `TauCeti.twistedCoinvariantsKer θ` is Mathlib's coinvariant
kernel of the twist by `θ` of left translation by `H`. -/
theorem twistedCoinvariantsKer_toSubmodule :
    (twistedCoinvariantsKer θ).toSubmodule =
      Coinvariants.ker (charTwist θ ((compactlySupportedRep k G G k).comp H.subtype)) :=
  (rfl)

/-- `TauCeti.twistedCoinvariantsKer θ` lies in a submodule `p` exactly when every function
`x ↦ f(h x) - θ(h) f(x)` does. -/
theorem twistedCoinvariantsKer_le_iff {p : Submodule k (compactlySupported k G k)} :
    (twistedCoinvariantsKer θ).toSubmodule ≤ p ↔
      ∀ (h : H) (f : compactlySupported k G k),
        compactlySupportedRep k G G k (h : G)⁻¹ f - (θ h : k) • f ∈ p := by
  refine ⟨fun hp h f ↦ hp (compactlySupportedRep_inv_sub_smul_mem_twistedCoinvariantsKer θ h f),
    fun hp ↦ ?_⟩
  rw [twistedCoinvariantsKer_toSubmodule, Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨h, f⟩, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, charTwist_compactlySupportedRep_sub_eq_smul]
  exact p.smul_mem _ (by simpa using hp h⁻¹ f)

/-- The **`θ`-twisted coinvariants** `C_c^∞(G, k)_{H, θ}` of the test functions under left
translation by `H`: the quotient of `C_c^∞(G, k)` by the span of the functions
`x ↦ f(h x) - θ(h) f(x)`, with `G` acting by right translation. -/
abbrev twistedCoinvariants : Representation k G
    (compactlySupported k G k ⧸ (twistedCoinvariantsKer θ).toSubmodule) :=
  (twistedCoinvariantsKer θ).quotient

end Span

section TwistedCoinvariants

variable {k G : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} (θ : H →* kˣ)

/-! ### Indicators of cosets of a compact open subgroup

The proof that the twisted integral is bijective works with a compact open subgroup `K` of `G`:
the right `K`-invariant test functions are the finitely supported functions on `G ⧸ K`, and
modulo the twisted span they are combinations of the indicators of the cosets of chosen
representatives of the double cosets `H \ G / K`. -/

section Coset

variable {θ} (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

/-- The test function on `G` attached to a finitely supported function on `G ⧸ K`. -/
private def cosetFun : (G ⧸ (K : Subgroup G) →₀ k) →ₗ[k] compactlySupported k G k :=
  Submodule.inclusion (compactlySupportedRightInvariant_le_compactlySupported _) ∘ₗ
    (compactlySupportedRightInvariantEquiv (R := k) (M := k) K hK).symm.toLinearMap

private theorem cosetFun_apply (φ : G ⧸ (K : Subgroup G) →₀ k) (y : G) :
    (cosetFun K hK φ).val y = φ y := by
  simp [cosetFun]

/-- The value of a coset indicator at a left translate `u * y` reads off the translated coset. -/
private theorem cosetFun_apply_mul (φ : G ⧸ (K : Subgroup G) →₀ k) (u y : G) :
    (cosetFun K hK φ).val (u * y) = φ (u • (y : G ⧸ (K : Subgroup G))) := by
  rw [cosetFun_apply, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- Every right `K`-invariant test function is a `cosetFun`. -/
private theorem exists_cosetFun_eq (f : compactlySupported k G k)
    (hf : ∀ u ∈ K, ∀ x, f.val (x * u) = f.val x) : ∃ φ, cosetFun K hK φ = f :=
  ⟨compactlySupportedRightInvariantEquiv (R := k) K hK
      ⟨f.val, mem_compactlySupportedRightInvariant.2 ⟨mem_compactlySupported.1 f.property, hf⟩⟩,
    Subtype.ext <| LocallyConstant.ext fun y ↦ by simp [cosetFun_apply]⟩

private theorem compactlySupportedRep_cosetFun_single (g : G) (q : G ⧸ (K : Subgroup G)) (c : k) :
    compactlySupportedRep k G G k g (cosetFun K hK (Finsupp.single q c)) =
      cosetFun K hK (Finsupp.single (g • q) c) :=
  Subtype.ext <| LocallyConstant.ext fun y ↦ by
    classical
    simp only [compactlySupportedRep_apply_coe, cosetFun_apply, Finsupp.single_apply]
    simp only [← MulAction.Quotient.smul_mk, eq_inv_smul_iff]

/-- Coset indicators are right `K`-invariant. -/
private theorem compactlySupportedRightRep_cosetFun {u : G} (hu : u ∈ K)
    (φ : G ⧸ (K : Subgroup G) →₀ k) :
    compactlySupportedRightRep k G k u (cosetFun K hK φ) = cosetFun K hK φ :=
  Subtype.ext <| LocallyConstant.ext fun y ↦ by
    simp [cosetFun_apply, QuotientGroup.mk_mul_of_mem _ hu]

/-- The Mackey subgroup `H ∩ x K x⁻¹` (`TauCeti.mackeySubgroup`) as an open subgroup of `H`: the
stabilizer of the coset `x K`. -/
private def cosetStabilizer (x : G) : OpenSubgroup H where
  toSubgroup := (mackeySubgroup x K H).subgroupOf H
  isOpen' := by
    convert K.isOpen.preimage (f := fun u : H ↦ x⁻¹ * u * x)
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const) using 1
    ext u
    simp [Subgroup.mem_subgroupOf]

private theorem mem_cosetStabilizer_iff_conj_mem {x : G} {u : H} :
    u ∈ cosetStabilizer K x ↔ x⁻¹ * u * x ∈ K := by
  rw [← OpenSubgroup.mem_toSubgroup]
  simp [cosetStabilizer, Subgroup.mem_subgroupOf]

/-- The open subgroup `TauCeti.cosetStabilizer K x` of `H` is the stabilizer of the coset `x K`
(`TauCeti.stabilizer_eq_mackeySubgroup_subgroupOf`). -/
private theorem mem_cosetStabilizer_iff (x : G) (u : H) :
    u ∈ cosetStabilizer K x ↔ (u : G) • (x : G ⧸ (K : Subgroup G)) = x := by
  have h := SetLike.ext_iff.1 (stabilizer_eq_mackeySubgroup_subgroupOf x K H) u
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Subgroup.mem_subgroupOf,
    mem_mackeySubgroup_iff] at h
  rw [mem_cosetStabilizer_iff_conj_mem, h]
  exact ⟨fun hu ↦ ⟨u.property, hu⟩, And.right⟩

include hK in
private theorem isCompact_cosetStabilizer (hH : IsClosed (H : Set G)) (x : G) :
    IsCompact ((cosetStabilizer (H := H) K x : OpenSubgroup H) : Set H) := by
  have he : Topology.IsClosedEmbedding fun u : H ↦ x⁻¹ * (u : G) * x :=
    ((Homeomorph.mulRight x).isClosedEmbedding.comp
      (Homeomorph.mulLeft x⁻¹).isClosedEmbedding).comp hH.isClosedEmbedding_subtypeVal
  exact (he.isCompact_preimage hK).of_isClosed_subset (cosetStabilizer K x).isClosed
    fun u hu ↦ mem_cosetStabilizer_iff_conj_mem K |>.1 hu

variable (θ) in
/-- Translating the coset by `h ∈ H` multiplies its indicator by `θ(h)⁻¹` modulo
`TauCeti.twistedCoinvariantsKer θ`. -/
private theorem cosetFun_single_smul_sub_mem (h : H) (q : G ⧸ (K : Subgroup G)) (c : k) :
    cosetFun K hK (Finsupp.single ((h : G) • q) c) -
      (θ h : k)⁻¹ • cosetFun K hK (Finsupp.single q c) ∈
      (twistedCoinvariantsKer θ).toSubmodule := by
  rw [← compactlySupportedRep_cosetFun_single]
  exact compactlySupportedRep_sub_smul_mem_twistedCoinvariantsKer θ h _

variable (θ) in
/-- If `θ` is nontrivial on the stabilizer `H ∩ x K x⁻¹` of the coset `x K`, then the indicator of
`x K` lies in `TauCeti.twistedCoinvariantsKer θ`. -/
private theorem cosetFun_single_mem_of_ne_one {x : G} {v : H} (hv : v ∈ cosetStabilizer K x)
    (hθv : θ v ≠ 1) :
    cosetFun K hK (Finsupp.single (x : G ⧸ (K : Subgroup G)) 1) ∈
      (twistedCoinvariantsKer θ).toSubmodule := by
  have h := cosetFun_single_smul_sub_mem θ K hK v x 1
  rw [(mem_cosetStabilizer_iff K x v).1 hv] at h
  replace h : (1 - (θ v : k)⁻¹) • cosetFun K hK (Finsupp.single (x : G ⧸ (K : Subgroup G)) 1) ∈
      (twistedCoinvariantsKer θ).toSubmodule := by
    rwa [sub_smul (M := compactlySupported k G k), one_smul]
  have hne : (1 - (θ v : k)⁻¹) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, inv_ne_one, Ne, ← Units.val_one, Units.val_inj]
    exact hθv
  simpa [smul_smul, inv_mul_cancel₀ hne] using
    Submodule.smul_mem _ (1 - (θ v : k)⁻¹)⁻¹ h

/-- A function in `c-Ind_H^G θ` that is right `K`-invariant and nonzero at `x` forces `θ` to be
trivial on the stabilizer `H ∩ x K x⁻¹`. -/
private theorem forall_cosetStabilizer_eq_one {F : (ofLinearCharacter θ).coindV H.subtype}
    (hF : ∀ u ∈ K, ∀ g, F (g * u) = F g) {x : G} (hx : F x ≠ 0) :
    ∀ v ∈ cosetStabilizer K x, θ v = 1 := by
  intro v hv
  have h := mem_invariants _ _ |>.1 ((ofLinearCharacter θ).coindV_val_mem_invariants_mackeySubgroup
    ((ofLinearCharacter θ).mem_invariants_coind_comp_subtype_iff.2 fun g u hu ↦ hF u hu g) x)
    ⟨v, OpenSubgroup.mem_toSubgroup.2 hv⟩
  rw [MonoidHom.comp_apply, Subgroup.subtype_apply, ofLinearCharacter_apply] at h
  rw [← Units.val_inj, Units.val_one]
  exact (mul_eq_right₀ hx).1 h

omit [IsTopologicalGroup G] in
/-- Two right `K`-invariant functions in `c-Ind_H^G θ` agreeing at the chosen representatives of
the double cosets `H \ G / K` are equal. -/
private theorem coindV_ext_of_out {F₁ F₂ : (ofLinearCharacter θ).coindV H.subtype}
    (h₁ : ∀ u ∈ K, ∀ g, F₁ (g * u) = F₁ g) (h₂ : ∀ u ∈ K, ∀ g, F₂ (g * u) = F₂ g)
    (h : ∀ q : DoubleCoset.Quotient (H : Set G) (K : Set G), F₁ q.out = F₂ q.out) : F₁ = F₂ := by
  refine Subtype.ext <| funext fun g ↦ ?_
  obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.mk_out_eq_mul H (K : Subgroup G) g
  have key (F : (ofLinearCharacter θ).coindV H.subtype) (hF : ∀ u ∈ K, ∀ g, F (g * u) = F g) :
      F (DoubleCoset.mk H K g).out = θ ⟨a, ha⟩ * F g := by
    rw [he, hF _ hb]
    simpa using F.property ⟨a, ha⟩ g
  have := h (DoubleCoset.mk H K g)
  rw [key F₁ h₁, key F₂ h₂] at this
  exact mul_left_cancel₀ (θ ⟨a, ha⟩).ne_zero this

variable (H) in
/-- The indicators of the cosets `c K` of chosen representatives `c` of the double cosets
`H \ G / K`, extended linearly to finitely supported functions on `H \ G / K`. -/
private def doubleCosetFun :
    (DoubleCoset.Quotient (H : Set G) (K : Set G) →₀ k) →ₗ[k] compactlySupported k G k :=
  Finsupp.linearCombination k fun q ↦
    cosetFun K hK (Finsupp.single ((q.out : G) : G ⧸ (K : Subgroup G)) 1)

/-- Modulo `TauCeti.twistedCoinvariantsKer θ`, every right `K`-invariant test function is a
combination of the indicators of the cosets of the chosen double coset representatives. -/
private theorem exists_cosetFun_sub_doubleCosetFun_mem (φ : G ⧸ (K : Subgroup G) →₀ k) :
    ∃ C, cosetFun K hK φ - doubleCosetFun H K hK C ∈ (twistedCoinvariantsKer θ).toSubmodule := by
  induction φ using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add φ₁ φ₂ h₁ h₂ =>
    obtain ⟨C₁, hC₁⟩ := h₁
    obtain ⟨C₂, hC₂⟩ := h₂
    refine ⟨C₁ + C₂, ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hC₁ hC₂
  | single p a =>
    -- Write the coset `p` as `h⁻¹ • c K` for the representative `c` of its double coset.
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨h, hh, k', hk', he⟩ := DoubleCoset.mk_out_eq_mul H (K : Subgroup G) y
    have hy : (y : G ⧸ (K : Subgroup G)) =
        ((⟨h, hh⟩⁻¹ : H) : G) • ((DoubleCoset.mk H K y).out : G ⧸ (K : Subgroup G)) := by
      have : ((⟨h, hh⟩⁻¹ : H) : G) * (h * y * k') = y * k' := by simp [mul_assoc]
      rw [he, MulAction.Quotient.smul_mk, smul_eq_mul, this, QuotientGroup.mk_mul_of_mem _ hk']
    refine ⟨Finsupp.single (DoubleCoset.mk H K y) ((θ ⟨h, hh⟩⁻¹ : k)⁻¹ * a), ?_⟩
    have hs : ∀ (q : G ⧸ (K : Subgroup G)) (c : k), cosetFun K hK (Finsupp.single q c) =
        c • cosetFun K hK (Finsupp.single q 1) := fun q c ↦ by
      rw [← map_smul, Finsupp.smul_single_one]
    have := Submodule.smul_mem _ a
      (cosetFun_single_smul_sub_mem θ K hK ⟨h, hh⟩⁻¹
        ((DoubleCoset.mk H K y).out : G ⧸ (K : Subgroup G)) 1)
    rw [← hy] at this
    convert this using 1
    rw [doubleCosetFun, Finsupp.linearCombination_single, hs, smul_sub, smul_smul, mul_comm a]

end Coset

/-! ### The twisted integral over `H` -/

variable (hH : IsClosed (H : Set G)) (hθ : IsSmoothCharacter θ)

/-- The locally constant function `u ↦ θ(u)⁻¹` on `H`. -/
private def invCharacter : LocallyConstant H k :=
  ⟨fun u ↦ ((θ u)⁻¹ : kˣ),
    (isSmoothCharacter_iff_isLocallyConstant.1 hθ).comp fun z : kˣ ↦ ((z⁻¹ : kˣ) : k)⟩

/-- The integrand `u ↦ θ(u)⁻¹ f(u g)` on `H` of the twisted integral, a test function on `H` since
`H` is closed. -/
def twistedIntegrand (f : compactlySupported k G k) (g : G) : compactlySupported k H k :=
  compactlySupported.smulLocallyConstant
    (compactlySupported.comapₗ k k (H.mulRightCocompactMap hH g) f) (invCharacter θ hθ)

@[simp]
theorem twistedIntegrand_apply (f : compactlySupported k G k) (g : G) (u : H) :
    (twistedIntegrand θ hH hθ f g : LocallyConstant H k) u = f.val (u * g) * (θ u : k)⁻¹ := by
  simp [twistedIntegrand, invCharacter]

variable {θ hH hθ}

/-- Right translating the test function right translates the integrand's parameter. -/
theorem twistedIntegrand_compactlySupportedRightRep (f : compactlySupported k G k) (g x : G) :
    twistedIntegrand θ hH hθ (compactlySupportedRightRep k G k g f) x =
      twistedIntegrand θ hH hθ f (x * g) :=
  Subtype.ext <| LocallyConstant.ext fun u ↦ by simp [mul_assoc]

/-- Left translating the test function by `h ∈ H` multiplies the integrand by `θ(h)⁻¹` and
translates it by `h`. -/
theorem twistedIntegrand_compactlySupportedRep (h : H) (f : compactlySupported k G k) (g : G) :
    twistedIntegrand θ hH hθ (compactlySupportedRep k G G k (h : G) f) g =
      (θ h : k)⁻¹ • compactlySupportedRep k H H k h (twistedIntegrand θ hH hθ f g) :=
  Subtype.ext <| LocallyConstant.ext fun u ↦ by
    simp [mul_assoc, mul_comm, mul_left_comm]

/-- The integrand vanishes where the test function does. -/
theorem twistedIntegrand_eq_zero_of_forall {f : compactlySupported k G k} {g : G}
    (hf : ∀ u : H, f.val (u * g) = 0) : twistedIntegrand θ hH hθ f g = 0 :=
  Subtype.ext <| LocallyConstant.ext fun u ↦ by simp [hf u]

/-- The integrand is additive in the test function. -/
theorem twistedIntegrand_add (f₁ f₂ : compactlySupported k G k) (g : G) :
    twistedIntegrand θ hH hθ (f₁ + f₂) g =
      twistedIntegrand θ hH hθ f₁ g + twistedIntegrand θ hH hθ f₂ g :=
  Subtype.ext <| LocallyConstant.ext fun u ↦ by simp [add_mul]

/-- The integrand is homogeneous in the test function. -/
theorem twistedIntegrand_smul (c : k) (f : compactlySupported k G k) (g : G) :
    twistedIntegrand θ hH hθ (c • f) g = c • twistedIntegrand θ hH hθ f g :=
  Subtype.ext <| LocallyConstant.ext fun u ↦ by simp [mul_assoc]

variable [IsMulCommutative H]

/-- Moving the parameter by `h ∈ H` multiplies the integrand by `θ(h)` and translates it by
`h⁻¹`. This uses that `H` is commutative. -/
theorem twistedIntegrand_mul_left (h : H) (f : compactlySupported k G k) (g : G) :
    twistedIntegrand θ hH hθ f (h * g) =
      (θ h : k) • compactlySupportedRep k H H k h⁻¹ (twistedIntegrand θ hH hθ f g) :=
  Subtype.ext <| LocallyConstant.ext fun u ↦ by
    have hc : (u : G) * h = h * u := by rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, mul_comm' u h]
    simp [← mul_assoc, hc, mul_comm]

variable (θ hH hθ) [T2Space G] (μ : HaarMeasureWithValues k H)

/-- The function `g ↦ ∫_H θ(u)⁻¹ f(u g) dμ(u)`, which satisfies `F(h g) = θ(h) F(g)` for `h ∈ H`. -/
private def twistedIntegralFun (f : compactlySupported k G k) :
    (ofLinearCharacter θ).coindV H.subtype :=
  ⟨fun g ↦ μ.integral (twistedIntegrand θ hH hθ f g), fun h g ↦ by
    simp [twistedIntegrand_mul_left]⟩

private theorem twistedIntegralFun_apply (f : compactlySupported k G k) (g : G) :
    (twistedIntegralFun θ hH hθ μ f : G → k) g = μ.integral (twistedIntegrand θ hH hθ f g) :=
  (rfl)

private theorem coind_twistedIntegralFun (f : compactlySupported k G k) (g : G) :
    (ofLinearCharacter θ).coind H.subtype g (twistedIntegralFun θ hH hθ μ f) =
      twistedIntegralFun θ hH hθ μ (compactlySupportedRightRep k G k g f) :=
  Subtype.ext <| funext fun x ↦ by
    simp [twistedIntegralFun_apply, twistedIntegrand_compactlySupportedRightRep]

private theorem twistedIntegralFun_mem_compactInduction (f : compactlySupported k G k) :
    twistedIntegralFun θ hH hθ μ f ∈ (ofLinearCharacter θ).compactInduction := by
  -- The stabilizer of `f` under right translation fixes the integral.
  have hsm :
      twistedIntegralFun θ hH hθ μ f ∈ ((ofLinearCharacter θ).coind H.subtype).smoothVectors :=
    mem_smoothVectors_iff.2 <| Subgroup.isOpen_mono (fun g hg ↦ by
        rw [mem_stabilizer, coind_twistedIntegralFun, mem_stabilizer.1 hg])
      (IsSmooth.isOpen_stabilizer (ρ := compactlySupportedRightRep k G k) f)
  refine mem_compactInduction_iff.2 ⟨hsm, ((mem_compactlySupported.1 f.property).isCompact.image
    (QuotientGroup.continuous_mk.comp continuous_inv)).of_isClosed_subset
      (isClosed_coindSupport_of_mem_smoothVectors hsm) ?_⟩
  -- If the integral is nonzero at `g`, then `f (u g) ≠ 0` for some `u ∈ H`, and
  -- `(u g)⁻¹ H = g⁻¹ H`.
  rw [coindSupport_def]
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : H, f.val (u * g) ≠ 0 := by
    by_contra! h
    exact hg (by rw [twistedIntegralFun_apply, twistedIntegrand_eq_zero_of_forall h, map_zero])
  exact ⟨u * g, subset_tsupport _ hu, by simp [QuotientGroup.mk_mul_of_mem _ (inv_mem u.property)]⟩

/-- The **twisted integral** `f ↦ (g ↦ ∫_H θ(u)⁻¹ f(u g) dμ(u))` from the right regular
representation on `C_c^∞(G, k)` to the compact induction `c-Ind_H^G θ`, for a closed commutative
subgroup `H`, a smooth character `θ` of `H` and a Haar measure `μ` on `H`
(`TauCeti.twistedIntegral_apply`). -/
def twistedIntegral : (compactlySupportedRightRep k G k).IntertwiningMap
    (ofLinearCharacter θ).compactInduction.toRepresentation where
  toFun f := ⟨twistedIntegralFun θ hH hθ μ f, twistedIntegralFun_mem_compactInduction θ hH hθ μ f⟩
  map_add' f₁ f₂ := Subtype.ext <| Subtype.ext <| funext fun g ↦ by
    simp [twistedIntegralFun_apply, twistedIntegrand_add]
  map_smul' c f := Subtype.ext <| Subtype.ext <| funext fun g ↦ by
    simp [twistedIntegralFun_apply, twistedIntegrand_smul]
  isIntertwining' g := LinearMap.ext fun f ↦ Subtype.ext <| by
    simp [coind_twistedIntegralFun]

/-- The twisted integral: `W f (g) = ∫_H θ(u)⁻¹ f(u g) dμ(u)`. -/
@[simp]
theorem twistedIntegral_apply (f : compactlySupported k G k) (g : G) :
    (twistedIntegral θ hH hθ μ f : (ofLinearCharacter θ).coindV H.subtype) g =
      μ.integral (twistedIntegrand θ hH hθ f g) :=
  (rfl)

/-- The twisted integral vanishes on `TauCeti.twistedCoinvariantsKer θ`. -/
theorem twistedCoinvariantsKer_le_ker_twistedIntegral :
    (twistedCoinvariantsKer θ).toSubmodule ≤
      LinearMap.ker (twistedIntegral θ hH hθ μ).toLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨h, f⟩, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, charTwist_compactlySupportedRep_sub_eq_smul]
  refine Submodule.smul_mem _ _ (Subtype.ext <| Subtype.ext <| funext fun g ↦ ?_)
  have := (θ h).ne_zero
  simp [twistedIntegral_apply, twistedIntegrand_compactlySupportedRep]

section Coset

variable {θ hH hθ μ} (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

/-- The twisted integral of the indicator of a coset `q` vanishes at `y` when `q` is not in the
`H`-orbit of `y K`. -/
private theorem twistedIntegral_cosetFun_single_eq_zero {q : G ⧸ (K : Subgroup G)} {y : G}
    (hq : ∀ u : H, (u : G) • (y : G ⧸ (K : Subgroup G)) ≠ q) (c : k) :
    (twistedIntegral θ hH hθ μ (cosetFun K hK (Finsupp.single q c)) :
      (ofLinearCharacter θ).coindV H.subtype) y = 0 := by
  classical
  rw [twistedIntegral_apply, twistedIntegrand_eq_zero_of_forall, map_zero]
  intro u
  rw [cosetFun_apply_mul, Finsupp.single_apply, ite_eq_right_iff.2 fun h ↦ absurd h.symm (hq u)]

/-- If `θ` is trivial on the stabilizer `H ∩ x K x⁻¹` of the coset `x K`, then the twisted integral
of the indicator of `x K` takes the value `μ(H ∩ x K x⁻¹)` at `x`. -/
private theorem twistedIntegral_cosetFun_single_self {x : G}
    (hθx : ∀ v ∈ cosetStabilizer K x, θ v = 1) :
    (twistedIntegral θ hH hθ μ (cosetFun K hK (Finsupp.single (x : G ⧸ (K : Subgroup G)) 1)) :
      (ofLinearCharacter θ).coindV H.subtype) x =
      μ ((cosetStabilizer K x).toCompactOpens (isCompact_cosetStabilizer K hK hH x)) := by
  classical
  have : twistedIntegrand θ hH hθ (cosetFun K hK (Finsupp.single (x : G ⧸ (K : Subgroup G)) 1)) x =
      ⟨compactOpenIndicator ((cosetStabilizer K x).toCompactOpens
        (isCompact_cosetStabilizer K hK hH x)) 1,
        compactOpenIndicator_mem_compactlySupported _ _⟩ :=
    Subtype.ext <| LocallyConstant.ext fun u ↦ by
      by_cases hu : u ∈ cosetStabilizer K x
      · rw [twistedIntegrand_apply, cosetFun_apply_mul, (mem_cosetStabilizer_iff K x u).1 hu,
          hθx u hu]
        simp [compactOpenIndicator_of_mem (OpenSubgroup.mem_toCompactOpens.2 hu)]
      · rw [twistedIntegrand_apply, cosetFun_apply_mul, Finsupp.single_apply,
          ite_eq_right_iff.2 fun h ↦ absurd h.symm (mt (mem_cosetStabilizer_iff K x u).2 hu)]
        simp [compactOpenIndicator_of_notMem (mt OpenSubgroup.mem_toCompactOpens.1 hu)]
  rw [twistedIntegral_apply, this, CompactOpensAddContent.integral_compactOpenIndicator,
    smul_eq_mul, mul_one]

/-- At a double coset representative `q.out`, the twisted integral of a combination of the coset
indicators only sees the term of `q`. -/
private theorem twistedIntegral_doubleCosetFun_out
    (C : DoubleCoset.Quotient (H : Set G) (K : Set G) →₀ k)
    (q : DoubleCoset.Quotient (H : Set G) (K : Set G)) :
    (twistedIntegral θ hH hθ μ (doubleCosetFun H K hK C) :
      (ofLinearCharacter θ).coindV H.subtype) q.out =
      C q * (twistedIntegral θ hH hθ μ
        (cosetFun K hK (Finsupp.single ((q.out : G) : G ⧸ (K : Subgroup G)) 1)) :
        (ofLinearCharacter θ).coindV H.subtype) q.out := by
  classical
  simp only [doubleCosetFun, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    Submodule.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single q (fun q' _ hq' ↦ ?_)
    (fun hq ↦ by simp [Finsupp.notMem_support_iff.1 hq])]
  · simp
  -- Distinct double cosets are disjoint, so the term of `q' ≠ q` vanishes at `q.out`.
  rw [← map_smul, Finsupp.smul_single_one, twistedIntegral_cosetFun_single_eq_zero]
  intro u hu
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq] at hu
  have hqq' := (DoubleCoset.eq (H := H) (K := K) (a := q.out) (b := q'.out)).2
    ⟨(u : G), u.property, _, hu, by group⟩
  rw [DoubleCoset.out_eq', DoubleCoset.out_eq'] at hqq'
  exact hq' hqq'.symm

end Coset

end TwistedCoinvariants

/-! ### The twisted coinvariants are the compact induction -/

section Equiv

variable {k G : Type*} [Field k] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [T2Space G] {H : Subgroup G} [IsMulCommutative H] (θ : H →* kˣ)
  (hH : IsClosed (H : Set G)) (hθ : IsSmoothCharacter θ) (μ : HaarMeasureWithValues k H)
  (hk : ∀ U : OpenSubgroup H, IsCompact (U : Set H) → HasUnitProOrder k U)

include hk in
omit [IsMulCommutative H] [WeaklyLocallyCompactSpace G] [T2Space G] in
/-- A nonzero Haar measure gives the compact open stabilizer `H ∩ x K x⁻¹` nonzero volume, as it
has invertible pro-order in `k`. -/
private theorem apply_cosetStabilizer_ne_zero (hμ : μ ≠ 0) {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (x : G) :
    μ ((cosetStabilizer K x).toCompactOpens (isCompact_cosetStabilizer K hK hH x)) ≠ 0 :=
  μ.apply_toCompactOpens_ne_zero _ (hk _ (isCompact_cosetStabilizer K hK hH x)) hμ

include hk in
/-- **The kernel of the twisted integral** is spanned by the functions `x ↦ f(h x) - θ(h) f(x)`,
for a nonzero Haar measure `μ` on `H`. -/
theorem ker_twistedIntegral (hμ : μ ≠ 0) :
    LinearMap.ker (twistedIntegral θ hH hθ μ).toLinearMap =
      (twistedCoinvariantsKer θ).toSubmodule := by
  refine le_antisymm (fun f hf ↦ ?_) (twistedCoinvariantsKer_le_ker_twistedIntegral θ hH hθ μ)
  -- `f` is right invariant under a compact open subgroup `K`, so modulo the twisted span it is a
  -- combination `∑ C q • 1_{c q K}` of indicators of cosets of double coset representatives.
  obtain ⟨K, hK, hKf⟩ :=
    exists_isCompact_openSubgroup_forall_mul_eq (mem_compactlySupported.1 f.property)
  obtain ⟨φ, rfl⟩ := exists_cosetFun_eq K hK f fun u hu x ↦ (hKf u hu x).2
  obtain ⟨C, hC⟩ := exists_cosetFun_sub_doubleCosetFun_mem (θ := θ) K hK φ
  have hW : twistedIntegral θ hH hθ μ (doubleCosetFun H K hK C) = 0 := by
    rw [LinearMap.mem_ker, IntertwiningMap.toLinearMap_apply] at hf
    simpa [hf] using
      LinearMap.mem_ker.1 (twistedCoinvariantsKer_le_ker_twistedIntegral θ hH hθ μ hC)
  rw [← sub_add_cancel (cosetFun K hK φ) (doubleCosetFun H K hK C)]
  refine Submodule.add_mem _ hC ?_
  -- Each term `C q • 1_{c q K}` lies in the twisted span: either `θ` is nontrivial on the
  -- stabilizer of `c q K`, or the twisted integral at `c q` forces `C q = 0`.
  rw [doubleCosetFun, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  by_cases hθq : ∀ v ∈ cosetStabilizer K q.out, θ v = 1
  · have h := twistedIntegral_doubleCosetFun_out (θ := θ) (hH := hH) (hθ := hθ) (μ := μ) K hK C q
    rw [hW, twistedIntegral_cosetFun_single_self K hK hθq] at h
    have hq : C q = 0 := by
      simpa [apply_cosetStabilizer_ne_zero hH μ hk hμ hK] using h.symm
    simp [hq]
  · push Not at hθq
    obtain ⟨v, hv, hθv⟩ := hθq
    exact Submodule.smul_mem _ _ (cosetFun_single_mem_of_ne_one θ K hK hv hθv)

include hk in
/-- **The twisted integral is surjective** onto `c-Ind_H^G θ`, for a nonzero Haar measure `μ` on
`H`. -/
theorem twistedIntegral_surjective (hμ : μ ≠ 0) :
    Function.Surjective (twistedIntegral θ hH hθ μ) := by
  intro Φ
  -- `Φ` is right invariant under a compact open subgroup `K`, and is supported on finitely many
  -- double cosets `H c K`.
  obtain ⟨hsm, hcpt⟩ := mem_compactInduction_iff.1 Φ.property
  obtain ⟨K, hK, hKΦ⟩ := mem_smoothVectors_iff_exists_isCompact_openSubgroup.1 hsm
  have hΦK : ∀ u ∈ K, ∀ g, (Φ : (ofLinearCharacter θ).coindV H.subtype) (g * u) =
      (Φ : (ofLinearCharacter θ).coindV H.subtype) g := fun u hu g ↦
    congrFun (congrArg Subtype.val (mem_stabilizer.1 (hKΦ hu))) g
  have hfin := (ofLinearCharacter θ).finite_of_isCompact_coindSupport K.isOpen
    (c := fun q : DoubleCoset.Quotient (H : Set G) (K : Set G) ↦ q.out) DoubleCoset.out_eq'
    (f := Φ) (fun u ↦ hKΦ u.property) hcpt
  -- The preimage is `∑ (Φ (c q) / μ(H ∩ c q K (c q)⁻¹)) • 1_{c q K}`.
  let C : DoubleCoset.Quotient (H : Set G) (K : Set G) →₀ k :=
    Finsupp.ofSupportFinite (fun q ↦ (Φ : (ofLinearCharacter θ).coindV H.subtype) q.out /
      μ ((cosetStabilizer K q.out).toCompactOpens (isCompact_cosetStabilizer K hK hH q.out)))
      (hfin.subset fun q hq h0 ↦ hq (by simp [h0]))
  refine ⟨doubleCosetFun H K hK C, Subtype.ext <| coindV_ext_of_out K (fun u hu g ↦ ?_) hΦK
    fun q ↦ ?_⟩
  · rw [twistedIntegral_apply, twistedIntegral_apply,
      ← twistedIntegrand_compactlySupportedRightRep, doubleCosetFun,
      Finsupp.linearCombination_apply, map_finsuppSum]
    simp only [map_smul, compactlySupportedRightRep_cosetFun K hK hu]
  · rw [twistedIntegral_doubleCosetFun_out]
    by_cases hq : (Φ : (ofLinearCharacter θ).coindV H.subtype) q.out = 0
    · simp [C, Finsupp.ofSupportFinite_coe, hq]
    · rw [twistedIntegral_cosetFun_single_self K hK (forall_cosetStabilizer_eq_one K hΦK hq)]
      simp [C, Finsupp.ofSupportFinite_coe, apply_cosetStabilizer_ne_zero hH μ hk hμ hK]

/-- The map from the twisted coinvariants induced by the twisted integral. It is the quotient lift
of the twisted integral followed by the inclusion of `c-Ind_H^G θ` into all coinduced functions,
restricted back to `c-Ind_H^G θ`. Lifting directly into `c-Ind_H^G θ` does not elaborate, because
`Representation.compactInduction` is not exposed to this module. -/
private def twistedCoinvariantsLift :
    (compactlySupported k G k ⧸ (twistedCoinvariantsKer θ).toSubmodule) →ₗ[k]
      (ofLinearCharacter θ).compactInduction.toSubmodule :=
  ((twistedCoinvariantsKer θ).toSubmodule.liftQ
    ((ofLinearCharacter θ).compactInduction.toSubmodule.subtype ∘ₗ
      (twistedIntegral θ hH hθ μ).toLinearMap) fun f hf ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply,
          LinearMap.mem_ker.1 (twistedCoinvariantsKer_le_ker_twistedIntegral θ hH hθ μ hf),
          map_zero]).codRestrict _ fun c ↦ by
    induction c using Submodule.Quotient.induction_on with
    | H f =>
      rw [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      exact (twistedIntegral θ hH hθ μ f).property

omit [WeaklyLocallyCompactSpace G] in
private theorem twistedCoinvariantsLift_mk (f : compactlySupported k G k) :
    twistedCoinvariantsLift θ hH hθ μ (Submodule.Quotient.mk f) = twistedIntegral θ hH hθ μ f :=
  Subtype.ext <| by
    rw [twistedCoinvariantsLift, LinearMap.codRestrict_apply, Submodule.liftQ_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, IntertwiningMap.toLinearMap_apply]

include hk in
private theorem twistedCoinvariantsLift_injective (hμ : μ ≠ 0) :
    Function.Injective (twistedCoinvariantsLift θ hH hθ μ) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  induction c using Submodule.Quotient.induction_on with
  | H f =>
    rw [twistedCoinvariantsLift_mk] at hc
    rw [Submodule.Quotient.mk_eq_zero, ← ker_twistedIntegral θ hH hθ μ hk hμ]
    exact LinearMap.mem_ker.2 hc

include hk in
private theorem twistedCoinvariantsLift_surjective (hμ : μ ≠ 0) :
    Function.Surjective (twistedCoinvariantsLift θ hH hθ μ) := fun Φ ↦ by
  obtain ⟨f, hf⟩ := twistedIntegral_surjective θ hH hθ μ hk hμ Φ
  exact ⟨Submodule.Quotient.mk f, hf⟩

/-- **Twisted coinvariants and compact induction.** For a closed commutative subgroup `H` of a
locally profinite group `G`, a smooth character `θ` of `H` and a nonzero Haar measure `μ` on `H`
with values in a field `k` in which the compact open subgroups of `H` have invertible pro-order,
the twisted integral
`f ↦ (g ↦ ∫_H θ(u)⁻¹ f(u g) dμ(u))` identifies the `θ`-twisted coinvariants
`C_c^∞(G, k)_{H, θ}` with the compact induction `c-Ind_H^G θ`, as representations of `G`. -/
def twistedCoinvariantsEquiv (hμ : μ ≠ 0) :
    (twistedCoinvariants θ).Equiv (ofLinearCharacter θ).compactInduction.toRepresentation :=
  .mk (LinearEquiv.ofBijective (twistedCoinvariantsLift θ hH hθ μ)
    ⟨twistedCoinvariantsLift_injective θ hH hθ μ hk hμ,
      twistedCoinvariantsLift_surjective θ hH hθ μ hk hμ⟩)
    fun g ↦ LinearMap.ext fun c ↦ by
      induction c using Submodule.Quotient.induction_on with
      | H f =>
        -- On the class of `f` both sides are the twisted integral of a right translate, by the
        -- `rfl` lemmas `LinearEquiv.ofBijective_apply`, `Subrepresentation.quotient_apply_mk` and
        -- `twistedCoinvariantsLift_mk`. Neither these rewrites nor `IntertwiningMap.isIntertwining`
        -- elaborate here, as `compactlySupported` is not exposed to this module, so the goal is
        -- closed by the intertwining identity up to these definitional equalities.
        exact LinearMap.congr_fun ((twistedIntegral θ hH hθ μ).isIntertwining' g) f

/-- The isomorphism `TauCeti.twistedCoinvariantsEquiv` sends the class of `f` to its twisted
integral. -/
@[simp]
theorem twistedCoinvariantsEquiv_mk (hμ : μ ≠ 0) (f : compactlySupported k G k) :
    twistedCoinvariantsEquiv θ hH hθ μ hk hμ (Submodule.Quotient.mk f) =
      twistedIntegral θ hH hθ μ f :=
  (rfl)

end Equiv

end TauCeti
