/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport
import TauCeti.MeasureTheory.Group.MapRestrict
import TauCeti.MeasureTheory.Integral.AddChar

/-!
# Ring maps reading a set of places: the induced character and Haar measure

Let `𝔸_f` be the finite adeles of a Dedekind domain, `Ô` its integral finite adeles, and `e_A`
the indicator of a set `A` of finite places. Let `O` be a subring of a topological ring `F`, such
as the integers of a finite product of non-archimedean local fields. A ring homomorphism
`π : 𝔸_f → F` **reads `A`** (`TauCeti.ReadsAt`) if `π x ∈ O` exactly when `e_A x ∈ Ô`, and `π` is
continuous with a continuous additive section `σ` such that `σ (π x) = e_A x`. The model case is
the projection onto the completions at a finite set `A`, with extension by zero as section.

Let `ψ₀` be a character of `𝔸_f` for which `Ô` is self-dual, such as the character
`TauCeti.WeilData.selfDualAddChar` of a CM field. The character `ψ_F = ψ₀ ∘ σ` of `F`
(`TauCeti.ReadsAt.addChar`) satisfies `ψ_F (π z) = ψ₀ (e_A z)` and has conductor `O`:
`ψ_F (t s) = 1` for all `s ∈ O` exactly when `t ∈ O`. Hence `∫_O ψ_F(t w) dμ(w)` is `1` for
`t ∈ O` and `0` otherwise, for any left invariant measure `μ` on `F` with `μ O = 1`.

Reading through `π` transports the analysis on `F` to the finite adeles. The ring `F` is
commutative, the subring `O` is open, and compact when every local integer ring is, `F` is a
topological ring, and `F` is second
countable when `𝔸_f` is. A locally constant function `Φ` with compact support on `F^ι` gives the
function `x ↦ Φ (π ∘ x)`, Schwartz–Bruhat above `A`. When the Dedekind domain has countably many
maximal ideals, all with finite residue fields, and `p` is finite, applying `π` coordinatewise
carries the Haar measure on `𝔸_f^p` giving `Ô^p` mass one, restricted to the vectors integral at
every place outside `A`, to the product `μ^p` of any left invariant measure `μ` on `F` with
`μ O = 1`. So integrals over that box of functions read through `π` are integrals over `F^p`.

## Main definitions

* `TauCeti.ReadsAt O A π`: `π` reads the components at `A`.
* `TauCeti.ReadsAt.lift`: the additive section `σ` with `σ (π x) = e_A x`.
* `TauCeti.ReadsAt.addChar`: the character `ψ_F = ψ₀ ∘ σ` of `F`.

## Main results

* `TauCeti.ReadsAt.apply_indicatorOne`: `π e_A = 1`, and
  `TauCeti.ReadsAt.apply_eq_zero_of_indicatorOne_mul_eq_zero`: `π x = 0` if `e_A x = 0`.
* `TauCeti.ReadsAt.addChar_apply_map`: `ψ_F (π z) = ψ₀ (e_A z)`.
* `TauCeti.ReadsAt.map_mem_of_mem`: `π` maps `Ô` into `O`.
* `TauCeti.ReadsAt.mem_integralAdeles_iff_mem_sIntegralAdeles`: a finite adele `x` is integral
  exactly when it is integral outside `A` and `π x ∈ O`.
* `TauCeti.ReadsAt.preimage_univ_pi_inter_integralBox_compl`: a vector has entries in `Ô` exactly
  when it is integral outside `A` and `π` maps its entries into `O`.
* `TauCeti.ReadsAt.forall_addChar_mul_eq_one_iff`: if `Ô` is self-dual for `ψ₀`, then `ψ_F` has
  conductor `O`.
* `TauCeti.ReadsAt.commute`: `F` is commutative.
* `TauCeti.ReadsAt.isOpen`: `O` is open in `F`.
* `TauCeti.ReadsAt.isCompact`: `O` is compact if every local integer ring is.
* `TauCeti.ReadsAt.exists_compactlySupported_eq_ite`: if every local integer ring is compact, the
  function equal to `c` on `Oⁿ` and to `0` elsewhere is locally constant with compact support.
* `TauCeti.ReadsAt.isTopologicalRing`: `F` is a topological ring.
* `TauCeti.ReadsAt.isEmbedding_lift`: the section `σ` embeds `F` into `𝔸_f`.
* `TauCeti.ReadsAt.isTopologicalAddGroup`: `F` is a topological additive group.
* `TauCeti.ReadsAt.secondCountableTopology`: if `𝔸_f` is second countable, so is `F`.
* `TauCeti.ReadsAt.sigmaFinite`: if `F` is second countable and translations of `F` are
  measurable, a left invariant measure `μ` on `F` with `μ O < ∞` is σ-finite.
* `TauCeti.ReadsAt.exists_isAddHaarMeasure_eq_one`: if every local integer ring is compact,
  `F` carries an additive Haar measure giving `O` mass one.
* `TauCeti.ReadsAt.map_cutGL`: `π` does not see the components of an invertible matrix outside `A`.
* `TauCeti.ReadsAt.isSchwartzBruhatAbove_comp`: `x ↦ Φ (π ∘ x)` is Schwartz–Bruhat above `A`.
* `TauCeti.ReadsAt.measurePreserving_comp`: if the Dedekind domain has countably many maximal
  ideals, all with finite residue fields, and `p` is finite, then `π` carries the Haar measure on
  the box of `𝔸_f^p` integral outside `A` to the product of a left invariant measure `μ` on `F`
  with `μ O = 1`.
* `TauCeti.ReadsAt.setIntegral_addChar_mul`: orthogonality of characters on `O`: if `Ô` is
  self-dual for `ψ₀` and `μ` is a left invariant measure on `F` with `μ O = 1`, then
  `∫_O ψ_F(t w) dμ(w)` is `1` if `t ∈ O` and `0` otherwise.
* `TauCeti.readsAt_restrictAway`: forgetting the places of a finite set `S` reads `Sᶜ`; the away
  character `TauCeti.GlobalNumberFields.shiftedFiniteAdeleAddCharAway` is its `addChar`.
* `TauCeti.readsAt_restrictAt`: the restriction `𝔸_f → ∏_{v ∈ S} K_v` to a finite set `S` reads
  `S`, with the integers `∏_{v ∈ S} 𝒪_v` and extension by zero as section.

## Attribution

`TauCeti.ReadsAt` is adapted from `New.Exchange.ReadsAt` in
`src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean`, and `TauCeti.ReadsAt.lift`,
`TauCeti.ReadsAt.addChar` and their lemmas from `New.Exchange.ReadsAt.lift`,
`New.Exchange.ReadsAt.ψ` and their lemmas in `src/Lib/Weil/MixedModel/Slices.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). Here the Dedekind domain, the subring `O` and the self-dual character `ψ₀` are arbitrary, and
`A` need not be disjoint from its conjugate. `TauCeti.ReadsAt.isSchwartzBruhatAbove_comp` and
`TauCeti.ReadsAt.measurePreserving_comp` are adapted from `New.Exchange.ReadsAt.isSchwartzBruhat`
in `src/Lib/Weil/DualPair/ThetaIntegrals.lean` and `New.Exchange.ReadsAt.measurePreserving_comp`
in `src/Lib/Weil/MixedModel/Slices.lean`, and `TauCeti.ReadsAt.setIntegral_addChar_mul` from
`New.Exchange.ReadsAt.setIntegral_psi_mul` in the same file, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean); here the measure on `F` is any left
invariant measure giving `O` mass one, and `Φ` is a function on vectors.
`TauCeti.readsAt_restrictAt` is adapted from `New.Exchange.SplitTameChar.readsAt` in
`src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of the same repository and commit;
there `S` is the set of ramified places of a split tame character, and the map and its section are
`New.evalPlaces` and `New.adeleOfLocal`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R K F : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Ring F] [TopologicalSpace F]

/-- A ring homomorphism `π : 𝔸_f → F` **reads the components at** a set `A` of finite places:
`π x ∈ O` exactly when `e_A x` is integral, and `π` is continuous with a continuous additive
section `σ` such that `σ (π x) = e_A x`, where `e_A` is the indicator of `A`. -/
structure ReadsAt (O : Subring F) (A : Set (HeightOneSpectrum R))
    (π : FiniteAdeleRing R K →+* F) : Prop where
  /-- `π x ∈ O` exactly when `e_A x` is integral. -/
  mem_iff (x : FiniteAdeleRing R K) : π x ∈ O ↔ indicatorOne A * x ∈ integralAdeles R K
  /-- `π` is continuous. -/
  continuous : Continuous π
  /-- `π` has a continuous additive section `σ` with `σ (π x) = e_A x`. -/
  exists_section : ∃ σ : F →+ FiniteAdeleRing R K,
    Continuous σ ∧ (∀ y, π (σ y) = y) ∧ ∀ x, σ (π x) = indicatorOne A * x

namespace ReadsAt

variable {O : Subring F} {A : Set (HeightOneSpectrum R)} {π : FiniteAdeleRing R K →+* F}
  (h : ReadsAt O A π) {M : Type*} [Monoid M] (ψ₀ : AddChar (FiniteAdeleRing R K) M)

/-- The additive section `σ` of `π` with `σ (π x) = e_A x`. It is unique, since `π` is
surjective. -/
noncomputable def lift : F →+ FiniteAdeleRing R K := h.exists_section.choose

theorem continuous_lift : Continuous h.lift := h.exists_section.choose_spec.1

@[simp]
theorem apply_lift (y : F) : π (h.lift y) = y := h.exists_section.choose_spec.2.1 y

@[simp]
theorem lift_apply_map (x : FiniteAdeleRing R K) : h.lift (π x) = indicatorOne A * x :=
  h.exists_section.choose_spec.2.2 x

include h in
/-- `π e_A = 1`, for `e_A` the indicator of `A`. -/
theorem apply_indicatorOne : π (indicatorOne A) = 1 := by
  rw [← h.apply_lift 1, ← map_one π, h.lift_apply_map, mul_one]

include h in
/-- `π` vanishes at the finite adeles whose components at `A` are zero. -/
theorem apply_eq_zero_of_indicatorOne_mul_eq_zero {x : FiniteAdeleRing R K}
    (hx : indicatorOne A * x = 0) : π x = 0 := by
  rw [← one_mul (π x), ← h.apply_indicatorOne, ← map_mul, hx, map_zero]

include h in
/-- A map reading a set of places is surjective, since it has a section. -/
theorem surjective : Function.Surjective π := fun y ↦ ⟨h.lift y, h.apply_lift y⟩

include h in
/-- `F` is commutative, being the image of the commutative ring `𝔸_f` under `π`. -/
theorem commute (a b : F) : Commute a b := by
  obtain ⟨x, rfl⟩ := h.surjective a
  obtain ⟨y, rfl⟩ := h.surjective b
  exact (Commute.all x y).map π

/-- The section `σ` of `π` with `σ (π x) = e_A x` is unique. -/
theorem eq_lift (σ : F →+ FiniteAdeleRing R K) (hσ : ∀ x, σ (π x) = indicatorOne A * x) :
    σ = h.lift :=
  AddMonoidHom.ext fun y ↦ by obtain ⟨x, rfl⟩ := h.surjective y; rw [hσ, lift_apply_map]

/-- The character `ψ_F = ψ₀ ∘ σ` of `F`, where `σ = h.lift` is the section of `π`. -/
noncomputable def addChar : AddChar F M := ψ₀.compAddMonoidHom h.lift

/-- The defining formula `ψ_F y = ψ₀ (σ y)`. -/
@[simp] theorem addChar_apply (y : F) : h.addChar ψ₀ y = ψ₀ (h.lift y) := (rfl)

/-- `ψ_F = ψ₀ ∘ σ` for any additive section `σ` with `σ (π x) = e_A x`. -/
theorem compAddMonoidHom_eq_addChar (σ : F →+ FiniteAdeleRing R K)
    (hσ : ∀ x, σ (π x) = indicatorOne A * x) : ψ₀.compAddMonoidHom σ = h.addChar ψ₀ := by
  rw [h.eq_lift σ hσ, addChar]

/-- `ψ_F (π z) = ψ₀ (e_A z)`. -/
theorem addChar_apply_map (z : FiniteAdeleRing R K) :
    h.addChar ψ₀ (π z) = ψ₀ (indicatorOne A * z) := by
  rw [addChar_apply, lift_apply_map]

/-- `ψ_F` is continuous if `ψ₀` is. -/
theorem continuous_addChar [TopologicalSpace M] (hψ₀ : Continuous ψ₀) :
    Continuous (h.addChar ψ₀) :=
  hψ₀.comp h.continuous_lift

include h in
/-- `π` maps integral finite adeles into `O`. -/
theorem map_mem_of_mem {x : FiniteAdeleRing R K} (hx : x ∈ integralAdeles R K) : π x ∈ O :=
  (h.mem_iff x).2 (mul_mem (indicatorOne_mem_integralAdeles A) hx)

include h in
/-- **Integrality read in two parts**: if `π` reads `A`, a finite adele `x` is integral exactly when
it is integral at every place outside `A` and `π x ∈ O`. -/
theorem mem_integralAdeles_iff_mem_sIntegralAdeles {x : FiniteAdeleRing R K} :
    x ∈ integralAdeles R K ↔ x ∈ sIntegralAdeles R K A ∧ π x ∈ O := by
  rw [h.mem_iff, indicatorOne_mul_mem_integralAdeles_iff, mem_integralAdeles, mem_sIntegralAdeles]
  refine ⟨fun hx ↦ ⟨fun v _ ↦ hx v, fun v _ ↦ hx v⟩, fun hx v ↦ ?_⟩
  by_cases hv : v ∈ A
  exacts [hx.2 v hv, hx.1 v hv]

/-- **`ψ_F` has conductor `O`**: if `Ô` is self-dual for `ψ₀`, then `ψ_F (t s) = 1` for every
`s ∈ O` exactly when `t ∈ O`. -/
theorem forall_addChar_mul_eq_one_iff
    (hψ₀ : ∀ z, (∀ u ∈ integralAdeles R K, ψ₀ (z * u) = 1) ↔ z ∈ integralAdeles R K) (t : F) :
    (∀ s ∈ O, h.addChar ψ₀ (t * s) = 1) ↔ t ∈ O := by
  obtain ⟨x, rfl⟩ := h.surjective t
  rw [h.mem_iff, ← hψ₀]
  refine ⟨fun h_triv u hu ↦ ?_, fun h_triv s hs ↦ ?_⟩
  · simpa [← map_mul, h.addChar_apply_map, mul_assoc] using h_triv (π u) (h.map_mem_of_mem hu)
  · obtain ⟨u, rfl⟩ := h.surjective s
    rw [← map_mul, h.addChar_apply_map, ← (isIdempotentElem_indicatorOne A).eq,
      mul_mul_mul_comm]
    exact h_triv _ ((h.mem_iff u).1 hs)

include h in
/-- The subring `O` read by `π` is open: it is the preimage of the open set `Ô` under the
continuous map `y ↦ e_A σ(y)`. -/
theorem isOpen : IsOpen (O : Set F) := by
  have h_pre : (O : Set F) = (fun y ↦ indicatorOne A * h.lift y) ⁻¹' integralAdeles R K := by
    ext y
    simp [← h.mem_iff, h.apply_lift]
  rw [h_pre]
  exact (isOpen_integralAdeles R K).preimage (continuous_const.mul h.continuous_lift)

include h in
/-- Applying the section `σ` to the coordinates of `π ∘ x` gives the projection `e_A x` of `x`
onto `A`. -/
theorem lift_comp_comp {ι : Type*} (x : ι → FiniteAdeleRing R K) :
    h.lift ∘ (π ∘ x) = projectPlaces A x :=
  funext fun i ↦ by simp [h.lift_apply_map, projectPlaces_eq_smul]

include h in
/-- Applying `π` to the coordinates of the projection onto `A` of a vector `x` gives the same
as applying it to the coordinates of `x`. -/
theorem comp_projectPlaces {ι : Type*} (x : ι → FiniteAdeleRing R K) :
    π ∘ projectPlaces A x = π ∘ x := by
  rw [← h.lift_comp_comp]
  exact funext fun i ↦ h.apply_lift (π (x i))

include h in
/-- A map reading `A` sends the indicator `e_A` to `1`. -/
theorem map_indicatorOne : π (indicatorOne A) = 1 := by
  rw [← mul_one (indicatorOne A), ← h.lift_apply_map, h.apply_lift, map_one]

include h in
/-- A vector `x` is integral at every place of `A` exactly when `π ∘ x` has coordinates in `O`. -/
theorem mem_integralBox_iff_forall_map_mem {ι : Type*} [Finite ι] {x : ι → FiniteAdeleRing R K} :
    x ∈ integralBox (K := K) A ↔ ∀ i, π (x i) ∈ O := by
  simp only [FiniteAdeleRing.mem_integralBox_iff, projectPlaces_eq_smul, Pi.smul_apply,
    smul_eq_mul, h.mem_iff]

include h in
/-- **`Ô^ι` splits at `A`**: a vector has integral entries exactly when `π` maps its entries into
`O` and it is integral at every place outside `A`. -/
theorem preimage_univ_pi_inter_integralBox_compl {ι : Type*} [Finite ι] :
    (fun x : ι → FiniteAdeleRing R K ↦ π ∘ x) ⁻¹' Set.univ.pi (fun _ ↦ (O : Set F)) ∩
        (integralBox (K := K) (ι := ι) Aᶜ : Set (ι → FiniteAdeleRing R K)) =
      Set.univ.pi fun _ ↦ (integralAdeles R K : Set (FiniteAdeleRing R K)) := by
  have h_box : (fun x : ι → FiniteAdeleRing R K ↦ π ∘ x) ⁻¹' Set.univ.pi (fun _ ↦ (O : Set F)) =
      (integralBox (K := K) (ι := ι) A : Set (ι → FiniteAdeleRing R K)) := by
    ext x
    simp [h.mem_integralBox_iff_forall_map_mem]
  rw [h_box, coe_integralBox_inter_coe_integralBox_compl, coe_piIntegralAdeles]

/-- A map reading `A` takes the same value at an invertible matrix `g` and at the matrix equal to
`g` at the places of `A` and to `1` elsewhere. -/
theorem map_cutGL {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] [TopologicalSpace F]
    {O : Subring F} {π : FiniteAdeleRing R K →+* F} (h : ReadsAt O A π)
    (g : Matrix.GeneralLinearGroup ι (FiniteAdeleRing R K)) :
    Matrix.GeneralLinearGroup.map π ((isIdempotentElem_indicatorOne A).cutGL g) =
      Matrix.GeneralLinearGroup.map π g := by
  simp [h.map_indicatorOne]

include h in
/-- **Functions read through `π` are Schwartz–Bruhat above `A`.** If `Φ` on `F^ι` is locally
constant with compact support, then `x ↦ Φ (π ∘ x)` on `𝔸_f^ι` is Schwartz–Bruhat above `A`. -/
theorem isSchwartzBruhatAbove_comp {ι : Type*} {Φ : (ι → F) → ℂ} (hΦ : IsLocallyConstant Φ)
    (hΦ_supp : HasCompactSupport Φ) :
    IsSchwartzBruhatAbove A fun x : ι → FiniteAdeleRing R K ↦ Φ (π ∘ x) := by
  -- The projected support lies in the image of `tsupport Φ` under the section, coordinatewise.
  refine isSchwartzBruhatAbove_iff.2 ⟨hΦ.comp_continuous (Pi.continuous_postcomp h.continuous),
    fun x ↦ by rw [h.comp_projectPlaces], (fun y ↦ h.lift ∘ y) '' tsupport Φ,
    hΦ_supp.isCompact.image (Pi.continuous_postcomp h.continuous_lift), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨π ∘ x, subset_tsupport _ hx, h.lift_comp_comp x⟩

/-- The section `σ` embeds `F` into `𝔸_f`: it is continuous, with continuous left inverse `π`. -/
theorem isEmbedding_lift : Topology.IsEmbedding h.lift :=
  Function.LeftInverse.isEmbedding h.apply_lift h.continuous h.continuous_lift

include h in
/-- If `𝔸_f` is second countable, so is `F`: the section `σ` embeds `F` into `𝔸_f`. -/
theorem secondCountableTopology [SecondCountableTopology (FiniteAdeleRing R K)] :
    SecondCountableTopology F :=
  h.isEmbedding_lift.isInducing.secondCountableTopology

include h in
/-- Addition and negation on `F` are continuous: the additive section `σ` embeds `F` into the
topological additive group `𝔸_f`. -/
theorem isTopologicalAddGroup : IsTopologicalAddGroup F :=
  h.isEmbedding_lift.isInducing.isTopologicalAddGroup h.lift

include h in
/-- `F` is a topological ring: `x y = π (σ x * σ y)` for the continuous section `σ`. -/
theorem isTopologicalRing : IsTopologicalRing F :=
  have := h.isTopologicalAddGroup
  have : ContinuousMul F := ⟨by
    have h_mul : (fun q : F × F ↦ q.1 * q.2) = fun q ↦ π (h.lift q.1 * h.lift q.2) := by
      ext q
      rw [map_mul, h.apply_lift, h.apply_lift]
    rw [h_mul]
    exact h.continuous.comp
      ((h.continuous_lift.comp continuous_fst).mul (h.continuous_lift.comp continuous_snd))⟩
  { }

include h in
/-- If every local integer ring is compact, then `O = π Ô` is compact. -/
theorem isCompact [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    IsCompact (O : Set F) := by
  have h_image : π '' integralAdeles R K = O := by
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx ↦ h.map_mem_of_mem hx) ?_
    intro y hy
    obtain ⟨x, rfl⟩ := h.surjective y
    exact ⟨indicatorOne A * x, (h.mem_iff x).1 hy, by rw [← h.lift_apply_map, h.apply_lift]⟩
  rw [← h_image]
  exact isCompact_integralAdeles.image h.continuous

include h in
/-- **The constant function on the integral points.** If every local integer ring is compact and
`n` is finite, the function on `Fⁿ` equal to `c` on `Oⁿ` and to `0` elsewhere is locally constant
with compact support. -/
theorem exists_compactlySupported_eq_ite
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] (S : Type*)
    {N : Type*} [Semiring S] [AddCommMonoid N] [Module S N] (n : Type*) [Finite n]
    [DecidablePred fun x : n → F ↦ ∀ i, x i ∈ O] (c : N) :
    ∃ Ψ : LocallyConstant.compactlySupported S (n → F) N,
      ∀ x, Ψ.val x = if ∀ i, x i ∈ O then c else 0 := by
  have : T2Space F := h.isEmbedding_lift.t2Space
  let B : TopologicalSpace.CompactOpens (n → F) :=
    ⟨⟨Set.univ.pi fun _ ↦ (O : Set F), isCompact_univ_pi fun _ ↦ h.isCompact⟩,
      isOpen_set_pi Set.finite_univ fun _ _ ↦ h.isOpen⟩
  refine ⟨⟨LocallyConstant.compactOpenIndicator B c,
    LocallyConstant.compactOpenIndicator_mem_compactlySupported B c⟩, fun x ↦ ?_⟩
  have hB : x ∈ B ↔ ∀ i, x i ∈ O := Set.mem_univ_pi
  split_ifs with hx
  · exact LocallyConstant.compactOpenIndicator_of_mem (hB.2 hx) c
  · exact LocallyConstant.compactOpenIndicator_of_notMem (mt hB.1 hx) c

open MeasureTheory in
include h in
/-- If `F` is second countable and its translations are measurable, a left invariant measure `μ`
on `F` with `μ O` finite is σ-finite: it is locally finite, the translates of the open set `O`
having finite mass. -/
theorem sigmaFinite [SecondCountableTopology F] [MeasurableSpace F] [MeasurableConstVAdd F F]
    (μ : Measure F) [μ.IsAddLeftInvariant] (hμ : μ O ≠ ⊤) : SigmaFinite μ := by
  have := h.isTopologicalAddGroup
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_vaddInvariant F h.isOpen
    ⟨0, O.zero_mem⟩ hμ
  infer_instance

open MeasureTheory in
include h in
/-- If every local integer ring is compact, the Borel space `F` carries an additive Haar measure
giving `O` mass one: `O` is a compact open neighbourhood of `0`. -/
theorem exists_isAddHaarMeasure_eq_one
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] [MeasurableSpace F]
    [BorelSpace F] : ∃ μ : Measure F, μ.IsAddHaarMeasure ∧ μ O = 1 := by
  have := h.isTopologicalAddGroup
  let O' : TopologicalSpace.PositiveCompacts F :=
    ⟨⟨O, h.isCompact⟩, by rw [h.isOpen.interior_eq]; exact ⟨0, O.zero_mem⟩⟩
  exact ⟨Measure.addHaarMeasure O', inferInstance, Measure.addHaarMeasure_self⟩

open MeasureTheory in
include h in
/-- **`π` carries Haar measure to Haar measure.** Let the Dedekind domain have countably many
maximal ideals, all with finite residue fields, let `p` be finite and let `μ` be a left invariant
measure on the Borel space `F` with `μ O = 1`. Applying `π` coordinatewise carries the Haar
measure on `𝔸_f^p` giving `Ô^p` mass one, restricted to the vectors integral at every place
outside `A`, to the product measure `μ^p` on `F^p`. -/
theorem measurePreserving_comp [Countable (HeightOneSpectrum R)]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] [MeasurableSpace F] [BorelSpace F]
    {p : Type*} [Fintype p] (μ : Measure F) [μ.IsAddLeftInvariant]
    (hμ : μ O = 1) :
    MeasurePreserving (fun b : p → FiniteAdeleRing R K ↦ π ∘ b)
      ((finiteVectorMeasure R K p).restrict
        (integralBox (K := K) (ι := p) Aᶜ : Set (p → FiniteAdeleRing R K)))
      (Measure.pi fun _ : p ↦ μ) := by
  -- Addition and negation on `F` are measurable, and `μ` is σ-finite.
  have := h.secondCountableTopology
  have := h.isTopologicalAddGroup
  have := h.sigmaFinite μ (by rw [hμ]; exact ENNReal.one_ne_top)
  have hπ_meas : Measurable π := h.continuous.measurable
  have h_meas : Measurable fun b : p → FiniteAdeleRing R K ↦ π ∘ b :=
    Measurable.of_eval fun i ↦ hπ_meas.comp (measurable_pi_apply i)
  refine ⟨h_meas, ?_⟩
  -- Translations by the lifts `e_A (σ ∘ z)` preserve the box, so
  -- `addMeasure_smul_map_restrict_eq_smul` applies; the preimage of `O ^ p` in
  -- the box is `Ô ^ p`, and both have mass one.
  have h_coe : ⇑(π.toAddMonoidHom.compLeft p) = fun b : p → FiniteAdeleRing R K ↦ π ∘ b :=
    funext fun b ↦ funext (AddMonoidHom.compLeft_apply π.toAddMonoidHom p b)
  have h_lift : (π.toAddMonoidHom.compLeft p).HasAddStableLifts
      (integralBox (K := K) (ι := p) Aᶜ : Set (p → FiniteAdeleRing R K)) := by
    refine AddMonoidHom.HasAddStableLifts.of_addSubgroup
      (integralBox (K := K) (ι := p) Aᶜ).toAddSubgroup fun z ↦ ⟨projectPlaces A (h.lift ∘ z),
        projectPlaces_mem_integralBox_compl (K := K) A (h.lift ∘ z), ?_⟩
    simp only [h_coe, h.comp_projectPlaces]
    exact funext fun i ↦ h.apply_lift (z i)
  have h_eq := Measure.addMeasure_smul_map_restrict_eq_smul
    (finiteVectorMeasure R K p) (Measure.pi fun _ : p ↦ μ) (by rw [h_coe]; exact h_meas) h_lift
    (MeasurableSet.univ_pi fun _ ↦ h.isOpen.measurableSet)
  rwa [h_coe, h.preimage_univ_pi_inter_integralBox_compl, finiteVectorMeasure_integral,
    Measure.pi_pi, Finset.prod_eq_one fun _ _ ↦ hμ, one_smul, one_smul] at h_eq

open MeasureTheory in
open scoped Classical in
/-- **Orthogonality of characters on `O`.** If `Ô` is self-dual for `ψ₀`, and `μ` is a left
invariant measure on `F` with `μ O = 1`, then `∫_O ψ_F(t w) dμ(w)` is `1` if `t ∈ O` and `0`
otherwise. -/
theorem setIntegral_addChar_mul [MeasurableSpace F] [OpensMeasurableSpace F] [MeasurableAdd F]
    (ψ₀ : AddChar (FiniteAdeleRing R K) Circle)
    (hψ₀ : ∀ z, (∀ u ∈ integralAdeles R K, ψ₀ (z * u) = 1) ↔ z ∈ integralAdeles R K)
    (μ : Measure F) [μ.IsAddLeftInvariant] (hμ : μ O = 1) (t : F) :
    ∫ w in (O : Set F), (h.addChar ψ₀ (t * w) : ℂ) ∂μ = if t ∈ O then 1 else 0 := by
  have hO : MeasurableSet (O : Set F) := h.isOpen.measurableSet
  split_ifs with ht
  · -- The character is trivial on `t O`, so the integral is the mass of `O`.
    rw [setIntegral_congr_fun hO (g := fun _ ↦ (1 : ℂ)) fun w hw ↦ by
        rw [(h.forall_addChar_mul_eq_one_iff ψ₀ hψ₀ t).2 ht w hw, Circle.coe_one],
      setIntegral_const, measureReal_def, hμ, ENNReal.toReal_one, Complex.real_smul,
      Complex.ofReal_one, mul_one]
  · -- The character `w ↦ ψ_F(t w)` is nontrivial on `O`, so its integral over `O` vanishes.
    obtain ⟨s, hs, hψs⟩ : ∃ s ∈ O, h.addChar ψ₀ (t * s) ≠ 1 := by
      by_contra! h_all
      exact ht ((h.forall_addChar_mul_eq_one_iff ψ₀ hψ₀ t).1 h_all)
    simpa using AddChar.setIntegral_vadd_addSubgroup_eq_zero
      ((h.addChar ψ₀).compAddMonoidHom (AddMonoidHom.mulLeft t)) μ O.toAddSubgroup 0 hs hψs

end ReadsAt

end TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)} (hS : S.Finite)

/-- Extending by zero the restriction away from a finite set `S` multiplies by `e_{Sᶜ}`. -/
@[simp]
theorem awayEquiv_symm_zero_restrictAway (x : FiniteAdeleRing R K) :
    (awayEquiv R K hS).symm (0, restrictAway K S x) = indicatorOne Sᶜ * x :=
  ext K fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]

/-- Extending by zero the restriction away from `S` multiplies by `e_{Sᶜ}`. -/
theorem extendByZero_restrictAway (x : FiniteAdeleRing R K) :
    extendByZero hS (restrictAway K S x) = indicatorOne Sᶜ * x := by
  rw [extendByZero_apply, awayEquiv_symm_zero_restrictAway]

/-- Extending by zero the restriction to a finite set `S` multiplies by `e_S`. -/
theorem extendByZeroAt_restrictAt (x : FiniteAdeleRing R K) :
    extendByZeroAt hS (restrictAt K S x) = indicatorOne S * x :=
  ext K fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)} (hS : S.Finite)

include hS in
/-- The restriction to the completions at a finite set `S` reads `S`, with the integers
`∏_{v ∈ S} 𝒪_v` and extension by zero as section. -/
theorem readsAt_restrictAt : ReadsAt (piIntegers K S) S (restrictAt K S) where
  mem_iff x := by
    rw [mem_piIntegers, indicatorOne_mul_mem_integralAdeles_iff]
    simp
  continuous := continuous_restrictAt K S
  exists_section := ⟨(extendByZeroAt hS).toAddMonoidHom, continuous_extendByZeroAt hS,
    restrictAt_extendByZeroAt hS, extendByZeroAt_restrictAt hS⟩

include hS in
/-- Forgetting the places of a finite set `S` reads the places outside `S`, with extension by zero
as section. -/
theorem readsAt_restrictAway : ReadsAt Away.integers Sᶜ
    (FiniteAdeleRing.restrictAway K S : FiniteAdeleRing R K →+* Away R K S) where
  mem_iff x := by
    rw [RingHom.coe_coe, ← awayEquiv_symm_zero_restrictAway hS x,
      awayEquiv_symm_zero_mem_integralAdeles_iff]
  continuous := (FiniteAdeleRing.restrictAway K S).continuous
  exists_section := ⟨extendByZero hS, continuous_extendByZero hS,
    fun y ↦ by rw [RingHom.coe_coe, restrictAway_extendByZero],
    fun x ↦ by rw [RingHom.coe_coe, extendByZero_restrictAway]⟩

end TauCeti
