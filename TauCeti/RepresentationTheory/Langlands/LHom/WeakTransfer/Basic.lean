/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import TauCeti.RepresentationTheory.Langlands.LHom.AtPlace

/-!
# Weak transfer of local classes along an L-homomorphism

Let `W` be the Weil group of a number field, acting on the dual groups `G₁` and `G₂` of two
reductive groups, with the local Weil maps `ι v : W_v → W` and the inertia groups `I v ⊆ W_v` at the
finite places `v`. An automorphic representation `π` of the first group has a spherical parameter at
almost all `v`. It is a `G₁(ℂ)`-conjugacy class of `G₁(ℂ) ⋊ (W_v ⧸ I v)` over the Frobenius element.
Langlands' principle of functoriality predicts for an L-homomorphism `φ` an automorphic
representation `Π` of the second group, if this group is quasi-split and `φ` is admissible, such
that at almost all `v` the L-homomorphism `φ` is unramified and maps the parameter of `π` to the
parameter of `Π`.

This file defines this relation between the parameters of `π` and `Π`, for arbitrary families of
local classes, and proves its formal properties. Automorphic representations do not occur: a
representation enters only through its *system of local classes*, which consists of a set of
conjugacy classes at every place where inertia acts trivially
(`TauCeti.Langlands.LGroup.LocalClasses`). For a representation this set has one element where the
representation is spherical, and it is empty elsewhere. The group `W`, the homomorphisms `ι v`, the
subgroups `I v` and the index set of places are arbitrary too. So the results apply to the Weil form
and to the Galois form of the L-group.

For given sets of systems of local classes on both sides, *weak functoriality* along `φ` says that
every system in the first set has a weak transfer in the second set. For the systems of all
automorphic representations of the two groups this is the assertion of the principle of
functoriality. It is a definition, and nothing is claimed about its truth.

## Main definitions

* `TauCeti.Langlands.LHom.IsLocalTransfer`: transfer at one place.
* `TauCeti.Langlands.LHom.IsWeakTransfer`: transfer at almost all places.
* `TauCeti.Langlands.LHom.IsWeaklyFunctorial`: weak functoriality for two sets of systems.

## Main results

* `TauCeti.Langlands.LHom.isWeakTransfer_id_iff`, `TauCeti.Langlands.LHom.IsWeakTransfer.comp`:
  identities and composites.
* `TauCeti.Langlands.LHom.isWeakTransfer_smul_iff`: weak transfer depends only on the equivalence
  class of the L-homomorphism.
* `TauCeti.Langlands.LHom.isWeakTransfer_conj_iff`: weak transfer does not depend on the choice of
  the homomorphisms `ι v` in their conjugacy classes.
* `TauCeti.Langlands.LHom.isWeakTransfer_congr_iff` and
  `TauCeti.Langlands.LHom.isWeaklyFunctorial_congr_iff`: weak transfer and weak functoriality do not
  depend on the choice of the affine groups up to equivariant isomorphism.
* `TauCeti.Langlands.LHom.isWeakTransfer_congr`: weak transfer depends on the classes at almost all
  places only. So it does not change if the maximal compact subgroups with respect to which
  representations are spherical are changed at finitely many places.
* `TauCeti.Langlands.LHom.IsWeaklyFunctorial.of_eventually_eq`: the same for weak functoriality.
* `TauCeti.Langlands.LHom.exists_isWeakTransfer_iff`: if almost all places are unramified, then
  every system with classes at almost all places has a weak transfer as a system of classes.
* `TauCeti.Langlands.LHom.isWeakTransfer_comap_iff`: compatibility with pull-back, for example from
  the Galois form to the Weil form.
* `TauCeti.Langlands.LHom.IsWeakTransfer.eventually_exists_nonempty_inter`: two weak transfers of
  the same system have common classes at almost all places.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§15 and 17.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
-/

public section

noncomputable section

open CategoryTheory Filter WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands

universe u

namespace LHom

open LGroup (ConjClass LocalClasses unramifiedAction)
open LGroup.ConjClass (unramifiedComapEquiv unramifiedCongr unramifiedConjEquiv)

variable {E : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B C : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C}

/-! ### One place -/

section Local

variable {W' : Type*} [Group W'] [TopologicalSpace W'] (ι ι' : W' →ₜ* W) (I : Subgroup W')
  [I.Normal]

/-- **Transfer at a place.** The set `d` of local classes of the target is a transfer of the set `c`
of local classes of the source if `I` acts trivially on both affine groups, `φ` is unramified at
the place, `c` is not empty, and `φ` maps the classes in `c` to classes in `d`. If `c` and `d`
consist of the spherical parameters of two representations, this says that both are spherical and
that `φ` maps the parameter of the first to the parameter of the second. -/
def IsLocalTransfer (φ : LHom σ τ) (c : LocalClasses σ (ι : W' →* W) I E)
    (d : LocalClasses τ (ι : W' →* W) I E) : Prop :=
  ∃ (hσ : I ≤ (σ.comp (ι : W' →* W)).ker) (hτ : I ≤ (τ.comp (ι : W' →* W)).ker)
    (h : I ≤ (φ.comap ι).cocycle.ker), (c hσ).Nonempty ∧
      Set.MapsTo (φ.atPlace hσ hτ h).mapConjClass (c hσ) (d hτ)

variable {ι ι' I} {φ : LHom σ τ} {ψ : LHom τ υ} {c : LocalClasses σ (ι : W' →* W) I E}
  {d d' : LocalClasses τ (ι : W' →* W) I E} {e : LocalClasses υ (ι : W' →* W) I E}

/-- The definition of transfer at a place. If `I` is known to act trivially, use
`TauCeti.Langlands.LHom.isLocalTransfer_iff`. -/
theorem isLocalTransfer_iff_exists :
    φ.IsLocalTransfer ι I c d ↔ ∃ (hσ : I ≤ (σ.comp (ι : W' →* W)).ker)
      (hτ : I ≤ (τ.comp (ι : W' →* W)).ker) (h : I ≤ (φ.comap ι).cocycle.ker),
        (c hσ).Nonempty ∧ Set.MapsTo (φ.atPlace hσ hτ h).mapConjClass (c hσ) (d hτ) :=
  .rfl

/-- Transfer at a place, if `I` is known to act trivially. -/
theorem isLocalTransfer_iff (hσ : I ≤ (σ.comp (ι : W' →* W)).ker)
    (hτ : I ≤ (τ.comp (ι : W' →* W)).ker) :
    φ.IsLocalTransfer ι I c d ↔ ∃ h : I ≤ (φ.comap ι).cocycle.ker, (c hσ).Nonempty ∧
      Set.MapsTo (φ.atPlace hσ hτ h).mapConjClass (c hσ) (d hτ) :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hσ, hτ, h⟩⟩

/-- **Transfer of single classes**: if `c` and `d` consist of one class each, then `d` is a transfer
of `c` exactly if `φ` is unramified and maps the class in `c` to the class in `d`. -/
theorem isLocalTransfer_iff_of_eq_singleton {hσ : I ≤ (σ.comp (ι : W' →* W)).ker}
    {hτ : I ≤ (τ.comp (ι : W' →* W)).ker} {x} {y} (hc : c hσ = {x}) (hd : d hτ = {y}) :
    φ.IsLocalTransfer ι I c d ↔
      ∃ h : I ≤ (φ.comap ι).cocycle.ker, (φ.atPlace hσ hτ h).mapConjClass x = y := by
  simp [isLocalTransfer_iff hσ hτ, hc, hd]

/-- An L-homomorphism with a transfer at a place is unramified there. -/
theorem IsLocalTransfer.le_ker_comap_cocycle (h : φ.IsLocalTransfer ι I c d) :
    I ≤ (φ.comap ι).cocycle.ker :=
  have ⟨_, _, h, _⟩ := h
  h

/-- A set of classes with a transfer at a place is not empty. -/
theorem IsLocalTransfer.exists_nonempty_source (h : φ.IsLocalTransfer ι I c d) :
    ∃ hσ, (c hσ).Nonempty :=
  have ⟨hσ, _, _, hc, _⟩ := h
  ⟨hσ, hc⟩

/-- A transfer at a place is not empty. -/
theorem IsLocalTransfer.exists_nonempty (h : φ.IsLocalTransfer ι I c d) :
    ∃ hτ, (d hτ).Nonempty :=
  have ⟨_, hτ, _, hc, hm⟩ := h
  ⟨hτ, hc.image _ |>.mono hm.image_subset⟩

/-- Two transfers at a place of the same set of classes have a common class. -/
theorem IsLocalTransfer.exists_nonempty_inter (h : φ.IsLocalTransfer ι I c d)
    (h' : φ.IsLocalTransfer ι I c d') : ∃ hτ, (d hτ ∩ d' hτ).Nonempty :=
  have ⟨_, hτ, _, ⟨_, hx⟩, hm⟩ := h
  have ⟨_, _, _, _, hm'⟩ := h'
  ⟨hτ, _, hm hx, hm' hx⟩

/-- **The identity**: `c` is a transfer of itself exactly if it is not empty. -/
@[simp]
theorem isLocalTransfer_id_iff :
    (LHom.id σ).IsLocalTransfer ι I c c ↔ ∃ hσ, (c hσ).Nonempty :=
  ⟨IsLocalTransfer.exists_nonempty_source, fun ⟨hσ, hc⟩ ↦
    ⟨hσ, hσ, le_ker_comap_cocycle_id, hc, by simpa using Set.mapsTo_id _⟩⟩

/-- **Transfers at a place compose.** -/
theorem IsLocalTransfer.comp (hψ : ψ.IsLocalTransfer ι I d e) (hφ : φ.IsLocalTransfer ι I c d) :
    (ψ.comp φ).IsLocalTransfer ι I c e := by
  obtain ⟨hσ, hτ, h, hc, hm⟩ := hφ
  obtain ⟨_, hυ, h', _, hm'⟩ := hψ
  refine ⟨hσ, hυ, le_ker_comap_cocycle_comp h' h, hc, ?_⟩
  rw [φ.atPlace_comp hσ hτ hυ h ψ h', mapConjClass_comp]
  exact hm'.comp hm

/-- **Transfer at a place depends only on the equivalence class** of the L-homomorphism. -/
@[simp]
theorem isLocalTransfer_smul_iff [SeparatelyContinuousMul (LGroup τ E)]
    (g : WithConv (B →ₐ[E] E)) :
    (g • φ).IsLocalTransfer ι I c d ↔ φ.IsLocalTransfer ι I c d := by
  refine exists_congr fun hσ ↦ exists_congr fun hτ ↦ ?_
  have hg : I ≤ ((g • φ).comap ι).cocycle.ker ↔ I ≤ (φ.comap ι).cocycle.ker :=
    φ.le_ker_comap_cocycle_smul_iff hτ g
  exact ⟨fun ⟨h, hc, hm⟩ ↦ ⟨hg.1 h, hc, φ.mapConjClass_atPlace_smul hσ hτ g h ▸ hm⟩,
    fun ⟨h, hc, hm⟩ ↦ ⟨hg.2 h, hc, (φ.mapConjClass_atPlace_smul hσ hτ g (hg.2 h)).symm ▸ hm⟩⟩

/-- **Transport of transfer at a place** along maps of classes. Let `φ` and `φ'` be L-homomorphisms
over `W` and `Q` such that `φ'` is unramified at the place for `ι'` exactly when `φ` is for `ι`. If
maps `eσ` and `eτ` of classes, the second of them injective, intertwine the maps induced by `φ` and
`φ'`, then transfer along `φ'` for the images of `c` and `d` is transfer along `φ` for `c` and `d`.
-/
private theorem isLocalTransfer_iff_of_image {Q : Type*} [Group Q] [TopologicalSpace Q]
    {A' B' : _root_.CommHopfAlgCat.{u} E} {σ' : Q →* Aut A'} {τ' : Q →* Aut B'}
    {φ' : LHom σ' τ'} {ι' : W' →ₜ* Q}
    {c' : LocalClasses σ' (ι' : W' →* Q) I E} {d' : LocalClasses τ' (ι' : W' →* Q) I E}
    (hσ : I ≤ (σ'.comp (ι' : W' →* Q)).ker ↔ I ≤ (σ.comp (ι : W' →* W)).ker)
    (hτ : I ≤ (τ'.comp (ι' : W' →* Q)).ker ↔ I ≤ (τ.comp (ι : W' →* W)).ker)
    (hφ : I ≤ (τ.comp (ι : W' →* W)).ker →
      (I ≤ (φ'.comap ι').cocycle.ker ↔ I ≤ (φ.comap ι).cocycle.ker))
    (eσ : ∀ h h', ConjClass (unramifiedAction σ (ι : W' →* W) I h) E →
      ConjClass (unramifiedAction σ' (ι' : W' →* Q) I h') E)
    (eτ : ∀ h h', ConjClass (unramifiedAction τ (ι : W' →* W) I h) E →
      ConjClass (unramifiedAction τ' (ι' : W' →* Q) I h') E)
    (hc : ∀ h h', c' h' = eσ h h' '' c h) (hd : ∀ h h', d' h' = eτ h h' '' d h)
    (heτ : ∀ h h', Function.Injective (eτ h h'))
    (H : ∀ hσ hτ h hσ' hτ' h' x, (φ'.atPlace hσ' hτ' h').mapConjClass (eσ hσ hσ' x) =
      eτ hτ hτ' ((φ.atPlace hσ hτ h).mapConjClass x)) :
    φ'.IsLocalTransfer ι' I c' d' ↔ φ.IsLocalTransfer ι I c d := by
  have key h₁ h₂ h h₁' h₂' h' : ((c' h₁').Nonempty ∧
      Set.MapsTo (φ'.atPlace h₁' h₂' h').mapConjClass (c' h₁') (d' h₂')) ↔
      (c h₁).Nonempty ∧ Set.MapsTo (φ.atPlace h₁ h₂ h).mapConjClass (c h₁) (d h₂) := by
    rw [hc h₁, hd h₂, Set.image_nonempty, Set.mapsTo_image_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
    rw [Function.comp_apply, H h₁ h₂ h, (heτ h₂ h₂').mem_set_image]
  exact ⟨fun ⟨h₁, h₂, h, h'⟩ ↦
      ⟨hσ.1 h₁, hτ.1 h₂, (hφ (hτ.1 h₂)).1 h, (key _ _ _ h₁ h₂ h).1 h'⟩,
    fun ⟨h₁, h₂, h, h'⟩ ↦ ⟨hσ.2 h₁, hτ.2 h₂, (hφ h₂).2 h, (key h₁ h₂ h _ _ _).2 h'⟩⟩

/-- **Transfer at a place does not depend on the choice of `ι` in its conjugacy class**, if the
classes are transported accordingly. -/
@[simp]
theorem isLocalTransfer_conj_iff {u : W} (hι : ∀ w, ι' w = u * ι w * u⁻¹) :
    φ.IsLocalTransfer ι' I (c.conj hι) (d.conj hι) ↔ φ.IsLocalTransfer ι I c d :=
  isLocalTransfer_iff_of_image
    (by rw [MonoidHom.ker_comp_eq_of_conj (f := (ι : W' →* W)) (f' := (ι' : W' →* W)) hι])
    (by rw [MonoidHom.ker_comp_eq_of_conj (f := (ι : W' →* W)) (f' := (ι' : W' →* W)) hι])
    (φ.le_ker_comap_cocycle_iff_of_conj · hι)
    (fun h h' ↦ unramifiedConjEquiv hι h h' E) (fun h h' ↦ unramifiedConjEquiv hι h h' E)
    (c.conj_apply hι) (d.conj_apply hι) (fun _ _ ↦ Equiv.injective _)
    fun hσ hτ h hσ' hτ' h' ↦ φ.mapConjClass_atPlace_unramifiedConjEquiv hσ hτ h hι hσ' hτ' h'

/-- **Transfer at a place does not depend on the affine groups up to isomorphism**: equivariant
isomorphisms of the sources and of the targets carry transfer along `φ` to transfer along the
transport of `φ`. -/
@[simp]
theorem isLocalTransfer_congr_iff {A' B' : _root_.CommHopfAlgCat.{u} E} {σ' : W →* Aut A'}
    {τ' : W →* Aut B'} (e : A ≅ A') (he : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' w).asIso.hom)
    (f : B ≅ B') (hf : ∀ w, (τ w).asIso.hom ≫ f.hom = f.hom ≫ (τ' w).asIso.hom) :
    (congr e he f hf φ).IsLocalTransfer ι I
        (.congr (ι := (ι : W' →* W)) (κ := (ι : W' →* W)) e (fun w ↦ he (ι w)) c)
        (.congr (ι := (ι : W' →* W)) (κ := (ι : W' →* W)) f (fun w ↦ hf (ι w)) d) ↔
      φ.IsLocalTransfer ι I c d :=
  isLocalTransfer_iff_of_image
    (by rw [Aut.ker_eq_of_iso (ρ := σ.comp (ι : W' →* W))
      (ρ' := σ'.comp (ι : W' →* W)) e fun w ↦ he (ι w)])
    (by rw [Aut.ker_eq_of_iso (ρ := τ.comp (ι : W' →* W))
      (ρ' := τ'.comp (ι : W' →* W)) f fun w ↦ hf (ι w)])
    (fun _ ↦ φ.le_ker_comap_cocycle_congr_iff e he f hf)
    (fun h h' ↦ unramifiedCongr e (fun w ↦ he (ι w)) h h' E)
    (fun h h' ↦ unramifiedCongr f (fun w ↦ hf (ι w)) h h' E)
    (LocalClasses.congr_apply _ _ c) (LocalClasses.congr_apply _ _ d)
    (fun _ _ ↦ Equiv.injective _)
    fun hσ hτ h hσ' hτ' h' ↦ φ.mapConjClass_atPlace_congr hσ hτ h e he f hf hσ' hτ' h'

/-- **Transfer at a place and pull-back**: transfer along the pull-back of `φ` along `κ : W → Q` for
`ι` is transfer along `φ` for `ι' = κ ∘ ι`. -/
@[simp]
theorem isLocalTransfer_comap_iff {Q : Type*} [Group Q] [TopologicalSpace Q] {σ : Q →* Aut A}
    {τ : Q →* Aut B} {φ : LHom σ τ} {κ : W →ₜ* Q} {ι' : W' →ₜ* Q} (hι : ∀ w, ι' w = κ (ι w))
    {c : LocalClasses σ (ι' : W' →* Q) I E} {d : LocalClasses τ (ι' : W' →* Q) I E} :
    (φ.comap κ).IsLocalTransfer ι I (c.comap (κ := (κ : W →* Q)) hι)
        (d.comap (κ := (κ : W →* Q)) hι) ↔ φ.IsLocalTransfer ι' I c d := by
  have hker {X : _root_.CommHopfAlgCat.{u} E} (ρ : Q →* Aut X) :
      I ≤ ((ρ.comp (κ : W →* Q)).comp (ι : W' →* W)).ker ↔ I ≤ (ρ.comp (ι' : W' →* Q)).ker := by
    simp [IsMemLE.le_iff_mem_imp_mem, MonoidHom.mem_ker, hι]
  have hφ : I ≤ ((φ.comap κ).comap ι).cocycle.ker ↔ I ≤ (φ.comap ι').cocycle.ker := by
    simp [IsMemLE.le_iff_mem_imp_mem, CrossedCocycle.mem_ker, hι, -comap_comap]
  exact isLocalTransfer_iff_of_image (hker σ) (hker τ) (fun _ ↦ hφ)
    (fun h h' ↦ unramifiedComapEquiv E hι h h') (fun h h' ↦ unramifiedComapEquiv E hι h h')
    (c.comap_apply hι) (d.comap_apply hι) (fun _ _ ↦ Equiv.injective _)
    fun hσ hτ h hσ' hτ' h' ↦ φ.mapConjClass_atPlace_comap hι hσ hτ hσ' hτ' h h'

end Local

/-! ### Almost all places -/

section Places

variable {P : Type*} {Wl : P → Type*} [∀ v, Group (Wl v)] [∀ v, TopologicalSpace (Wl v)]
  (ι ι' : ∀ v, Wl v →ₜ* W) (I : ∀ v, Subgroup (Wl v)) [∀ v, (I v).Normal]

/-- **Weak transfer** of systems of local classes. The system `d` for the target is a weak transfer
of the system `c` for the source along `φ` if it is a transfer at all but finitely many places. For
the systems of spherical parameters of two representations `π` and `Π` this says that `Π` is a weak
functorial lift of `π` along `φ`. -/
def IsWeakTransfer (φ : LHom σ τ) (c : ∀ v, LocalClasses σ (ι v : Wl v →* W) (I v) E)
    (d : ∀ v, LocalClasses τ (ι v : Wl v →* W) (I v) E) : Prop :=
  ∀ᶠ v in cofinite, φ.IsLocalTransfer (ι v) (I v) (c v) (d v)

/-- **Weak functoriality** along `φ`, for a set `𝒜` of systems of local classes for the source and a
set `ℬ` of systems for the target: every system in `𝒜` has a weak transfer in `ℬ`. If `𝒜` and `ℬ`
are the systems of spherical parameters of all automorphic representations of two reductive groups,
the second of which is quasi-split, and if `φ` is admissible, this is the assertion of Langlands'
principle of functoriality for `φ`. It is a definition, not a theorem. -/
def IsWeaklyFunctorial (φ : LHom σ τ) (𝒜 : Set (∀ v, LocalClasses σ (ι v : Wl v →* W) (I v) E))
    (ℬ : Set (∀ v, LocalClasses τ (ι v : Wl v →* W) (I v) E)) : Prop :=
  ∀ c ∈ 𝒜, ∃ d ∈ ℬ, φ.IsWeakTransfer ι I c d

variable {ι ι' I} {φ : LHom σ τ} {ψ : LHom τ υ}
  {c c' : ∀ v, LocalClasses σ (ι v : Wl v →* W) (I v) E}
  {d d' : ∀ v, LocalClasses τ (ι v : Wl v →* W) (I v) E}
  {e : ∀ v, LocalClasses υ (ι v : Wl v →* W) (I v) E}
  {𝒜 𝒜' : Set (∀ v, LocalClasses σ (ι v : Wl v →* W) (I v) E)}
  {ℬ ℬ' : Set (∀ v, LocalClasses τ (ι v : Wl v →* W) (I v) E)}
  {𝒞 : Set (∀ v, LocalClasses υ (ι v : Wl v →* W) (I v) E)}

/-- The definition of weak transfer. -/
theorem isWeakTransfer_iff :
    φ.IsWeakTransfer ι I c d ↔
      ∀ᶠ v in cofinite, φ.IsLocalTransfer (ι v) (I v) (c v) (d v) :=
  .rfl

/-- The definition of weak functoriality. -/
theorem isWeaklyFunctorial_iff :
    φ.IsWeaklyFunctorial ι I 𝒜 ℬ ↔ ∀ c ∈ 𝒜, ∃ d ∈ ℬ, φ.IsWeakTransfer ι I c d :=
  .rfl

/-- **Weak transfer depends on the classes at almost all places only.** -/
theorem isWeakTransfer_congr (hc : ∀ᶠ v in cofinite, c v = c' v)
    (hd : ∀ᶠ v in cofinite, d v = d' v) :
    φ.IsWeakTransfer ι I c d ↔ φ.IsWeakTransfer ι I c' d' :=
  eventually_congr <| by filter_upwards [hc, hd] with v hc hd using by rw [hc, hd]

/-- Along an L-homomorphism with a weak transfer, almost all places are unramified. -/
theorem IsWeakTransfer.eventually_le_ker_comap_cocycle (h : φ.IsWeakTransfer ι I c d) :
    ∀ᶠ v in cofinite, I v ≤ (φ.comap (ι v)).cocycle.ker :=
  h.mono fun _ ↦ IsLocalTransfer.le_ker_comap_cocycle

/-- A system with a weak transfer has classes at almost all places. -/
theorem IsWeakTransfer.eventually_exists_nonempty_source (h : φ.IsWeakTransfer ι I c d) :
    ∀ᶠ v in cofinite, ∃ hσ, (c v hσ).Nonempty :=
  h.mono fun _ ↦ IsLocalTransfer.exists_nonempty_source

/-- A weak transfer has classes at almost all places. -/
theorem IsWeakTransfer.eventually_exists_nonempty (h : φ.IsWeakTransfer ι I c d) :
    ∀ᶠ v in cofinite, ∃ hτ, (d v hτ).Nonempty :=
  h.mono fun _ ↦ IsLocalTransfer.exists_nonempty

/-- **Weak transfer if almost all places are unramified.** If `I v` acts trivially on both affine
groups and `φ` is unramified at almost all places, then weak transfer is a condition on the classes
only. -/
theorem isWeakTransfer_iff_of_eventually
    (hσ : ∀ᶠ v in cofinite, I v ≤ (σ.comp (ι v : Wl v →* W)).ker)
    (hτ : ∀ᶠ v in cofinite, I v ≤ (τ.comp (ι v : Wl v →* W)).ker)
    (hφ : ∀ᶠ v in cofinite, I v ≤ (φ.comap (ι v)).cocycle.ker) :
    φ.IsWeakTransfer ι I c d ↔ ∀ᶠ v in cofinite, ∀ hσ hτ h, (c v hσ).Nonempty ∧
      Set.MapsTo (φ.atPlace (ι := ι v) hσ hτ h).mapConjClass (c v hσ) (d v hτ) :=
  eventually_congr <| by
    filter_upwards [hσ, hτ, hφ] with v hσ hτ h
    exact ⟨fun ⟨_, _, _, h⟩ _ _ _ ↦ h, fun H ↦ ⟨hσ, hτ, h, H hσ hτ h⟩⟩

/-- **Existence of weak transfers of systems of classes.** If `I v` acts trivially on the target and
`φ` is unramified at almost all places, then a system for the source has a weak transfer exactly if
it has classes at almost all places. The transfer is a system of classes, and it need not come from
an automorphic representation. -/
theorem exists_isWeakTransfer_iff (hτ : ∀ᶠ v in cofinite, I v ≤ (τ.comp (ι v : Wl v →* W)).ker)
    (hφ : ∀ᶠ v in cofinite, I v ≤ (φ.comap (ι v)).cocycle.ker) :
    (∃ d, φ.IsWeakTransfer ι I c d) ↔ ∀ᶠ v in cofinite, ∃ hσ, (c v hσ).Nonempty := by
  refine ⟨fun ⟨_, h⟩ ↦ h.eventually_exists_nonempty_source, fun hc ↦
    ⟨fun v hτ ↦ {y | ∃ hσ h, ∃ x ∈ c v hσ, (φ.atPlace (ι := ι v) hσ hτ h).mapConjClass x = y}, ?_⟩⟩
  filter_upwards [hc, hτ, hφ] with v ⟨hσ, hc⟩ hτ h
  exact ⟨hσ, hτ, h, hc, fun x hx ↦ ⟨hσ, h, x, hx, rfl⟩⟩

/-- **Uniqueness at almost all places**: two weak transfers of the same system have a common class
at almost all places. If they have at most one class at each place, then they agree at almost all
places. -/
theorem IsWeakTransfer.eventually_exists_nonempty_inter (h : φ.IsWeakTransfer ι I c d)
    (h' : φ.IsWeakTransfer ι I c d') : ∀ᶠ v in cofinite, ∃ hτ, (d v hτ ∩ d' v hτ).Nonempty := by
  filter_upwards [h, h'] with v h h' using h.exists_nonempty_inter h'

/-- **The identity**: a system is a weak transfer of itself exactly if it has classes at almost all
places. -/
@[simp]
theorem isWeakTransfer_id_iff :
    (LHom.id σ).IsWeakTransfer ι I c c ↔ ∀ᶠ v in cofinite, ∃ hσ, (c v hσ).Nonempty := by
  simp only [isWeakTransfer_iff, isLocalTransfer_id_iff]

/-- **Weak transfers compose.** -/
theorem IsWeakTransfer.comp (hψ : ψ.IsWeakTransfer ι I d e) (hφ : φ.IsWeakTransfer ι I c d) :
    (ψ.comp φ).IsWeakTransfer ι I c e := by
  filter_upwards [hψ, hφ] with v hψ hφ using hψ.comp hφ

/-- **Weak transfer depends only on the equivalence class** of the L-homomorphism. -/
@[simp]
theorem isWeakTransfer_smul_iff [SeparatelyContinuousMul (LGroup τ E)]
    (g : WithConv (B →ₐ[E] E)) :
    (g • φ).IsWeakTransfer ι I c d ↔ φ.IsWeakTransfer ι I c d := by
  simp only [isWeakTransfer_iff, isLocalTransfer_smul_iff]

/-- **Weak transfer does not depend on the choice of the homomorphisms `ι v`** in their conjugacy
classes, if the classes are transported accordingly. -/
@[simp]
theorem isWeakTransfer_conj_iff {u : P → W} (hι : ∀ v w, ι' v w = u v * ι v w * (u v)⁻¹) :
    φ.IsWeakTransfer ι' I (fun v ↦ (c v).conj (hι v)) (fun v ↦ (d v).conj (hι v)) ↔
      φ.IsWeakTransfer ι I c d := by
  simp only [isWeakTransfer_iff, isLocalTransfer_conj_iff]

/-- **Weak transfer does not depend on the affine groups up to isomorphism.** Equivariant
isomorphisms of the sources and of the targets carry weak transfer along `φ` to weak transfer along
the transport of `φ`. For two choices of pinned dual groups, see
`TauCeti.Langlands.LHom.isWeakTransfer_changeOfPinning_iff`. -/
@[simp]
theorem isWeakTransfer_congr_iff {A' B' : _root_.CommHopfAlgCat.{u} E} {σ' : W →* Aut A'}
    {τ' : W →* Aut B'} (e : A ≅ A') (he : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' w).asIso.hom)
    (f : B ≅ B') (hf : ∀ w, (τ w).asIso.hom ≫ f.hom = f.hom ≫ (τ' w).asIso.hom) :
    (congr e he f hf φ).IsWeakTransfer ι I
        (fun v ↦ .congr (ι := (ι v : Wl v →* W)) (κ := (ι v : Wl v →* W)) e
          (fun w ↦ he (ι v w)) (c v))
        (fun v ↦ .congr (ι := (ι v : Wl v →* W)) (κ := (ι v : Wl v →* W)) f
          (fun w ↦ hf (ι v w)) (d v)) ↔ φ.IsWeakTransfer ι I c d := by
  simp only [isWeakTransfer_iff, isLocalTransfer_congr_iff]

/-- **Weak transfer and pull-back**: weak transfer along the pull-back of `φ` along `κ : W → Q` is
weak transfer along `φ` for the homomorphisms `ι' v = κ ∘ ι v`. For the homomorphism `κ` from the
Weil group to the Galois group this compares the Galois form with its inflation. -/
@[simp]
theorem isWeakTransfer_comap_iff {Q : Type*} [Group Q] [TopologicalSpace Q] {σ : Q →* Aut A}
    {τ : Q →* Aut B} {φ : LHom σ τ} {κ : W →ₜ* Q} {ι' : ∀ v, Wl v →ₜ* Q}
    (hι : ∀ v w, ι' v w = κ (ι v w)) {c : ∀ v, LocalClasses σ (ι' v : Wl v →* Q) (I v) E}
    {d : ∀ v, LocalClasses τ (ι' v : Wl v →* Q) (I v) E} :
    (φ.comap κ).IsWeakTransfer ι I (fun v ↦ (c v).comap (κ := (κ : W →* Q)) (hι v))
        (fun v ↦ (d v).comap (κ := (κ : W →* Q)) (hι v)) ↔ φ.IsWeakTransfer ι' I c d := by
  simp only [isWeakTransfer_iff, isLocalTransfer_comap_iff]

/-! ### Weak functoriality -/

/-- **Weak functoriality depends on the classes at almost all places only.** It passes to sets `𝒜'`
and `ℬ'` if every system in `𝒜'` agrees at almost all places with a system in `𝒜`, and every system
in `ℬ` with a system in `ℬ'`. -/
theorem IsWeaklyFunctorial.of_eventually_eq (h : φ.IsWeaklyFunctorial ι I 𝒜 ℬ)
    (h𝒜 : ∀ c' ∈ 𝒜', ∃ c ∈ 𝒜, ∀ᶠ v in cofinite, c v = c' v)
    (hℬ : ∀ d ∈ ℬ, ∃ d' ∈ ℬ', ∀ᶠ v in cofinite, d v = d' v) :
    φ.IsWeaklyFunctorial ι I 𝒜' ℬ' := fun c' hc' ↦
  have ⟨c, hc, hcc'⟩ := h𝒜 c' hc'
  have ⟨d, hd, hcd⟩ := h c hc
  have ⟨d', hd', hdd'⟩ := hℬ d hd
  ⟨d', hd', (isWeakTransfer_congr hcc' hdd').1 hcd⟩

/-- Weak functoriality for fewer systems of the source and more systems of the target. -/
theorem IsWeaklyFunctorial.mono (h : φ.IsWeaklyFunctorial ι I 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    φ.IsWeaklyFunctorial ι I 𝒜' ℬ' :=
  h.of_eventually_eq (fun c hc ↦ ⟨c, h𝒜 hc, .of_forall fun _ ↦ rfl⟩)
    fun d hd ↦ ⟨d, hℬ hd, .of_forall fun _ ↦ rfl⟩

/-- **Weak functoriality along the identity** holds exactly if the systems have classes at almost
all places. In this case every system is a weak transfer of itself. -/
@[simp]
theorem isWeaklyFunctorial_id_iff :
    (LHom.id σ).IsWeaklyFunctorial ι I 𝒜 𝒜 ↔
      ∀ c ∈ 𝒜, ∀ᶠ v in cofinite, ∃ hσ, (c v hσ).Nonempty :=
  ⟨fun h c hc ↦ have ⟨_, _, hcd⟩ := h c hc; hcd.eventually_exists_nonempty_source,
    fun h c hc ↦ ⟨c, hc, isWeakTransfer_id_iff.2 (h c hc)⟩⟩

/-- **Weak functoriality and composition**: weak functoriality along `φ` and along `ψ` implies weak
functoriality along `ψ ∘ φ`. -/
theorem IsWeaklyFunctorial.comp (hψ : ψ.IsWeaklyFunctorial ι I ℬ 𝒞)
    (hφ : φ.IsWeaklyFunctorial ι I 𝒜 ℬ) : (ψ.comp φ).IsWeaklyFunctorial ι I 𝒜 𝒞 := fun c hc ↦
  have ⟨d, hd, hcd⟩ := hφ c hc
  have ⟨e, he, hde⟩ := hψ d hd
  ⟨e, he, hde.comp hcd⟩

/-- **Weak functoriality depends only on the equivalence class** of the L-homomorphism. -/
@[simp]
theorem isWeaklyFunctorial_smul_iff [SeparatelyContinuousMul (LGroup τ E)]
    (g : WithConv (B →ₐ[E] E)) :
    (g • φ).IsWeaklyFunctorial ι I 𝒜 ℬ ↔ φ.IsWeaklyFunctorial ι I 𝒜 ℬ := by
  simp only [isWeaklyFunctorial_iff, isWeakTransfer_smul_iff]

/-- **Weak functoriality does not depend on the choice of the homomorphisms `ι v`** in their
conjugacy classes, if the systems are transported accordingly. -/
@[simp]
theorem isWeaklyFunctorial_conj_iff {u : P → W} (hι : ∀ v w, ι' v w = u v * ι v w * (u v)⁻¹) :
    φ.IsWeaklyFunctorial ι' I ((fun c v ↦ (c v).conj (hι v)) '' 𝒜)
        ((fun d v ↦ (d v).conj (hι v)) '' ℬ) ↔ φ.IsWeaklyFunctorial ι I 𝒜 ℬ := by
  simp only [isWeaklyFunctorial_iff, Set.forall_mem_image, Set.exists_mem_image,
    isWeakTransfer_conj_iff]

/-- **Weak functoriality does not depend on the affine groups up to isomorphism**: equivariant
isomorphisms of the sources and of the targets carry weak functoriality along `φ` to weak
functoriality along the transport of `φ`. -/
@[simp]
theorem isWeaklyFunctorial_congr_iff {A' B' : _root_.CommHopfAlgCat.{u} E} {σ' : W →* Aut A'}
    {τ' : W →* Aut B'} (e : A ≅ A') (he : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' w).asIso.hom)
    (f : B ≅ B') (hf : ∀ w, (τ w).asIso.hom ≫ f.hom = f.hom ≫ (τ' w).asIso.hom) :
    (congr e he f hf φ).IsWeaklyFunctorial ι I
        ((fun c v ↦ .congr (ι := (ι v : Wl v →* W)) (κ := (ι v : Wl v →* W)) e
          (fun w ↦ he (ι v w)) (c v)) '' 𝒜)
        ((fun d v ↦ .congr (ι := (ι v : Wl v →* W)) (κ := (ι v : Wl v →* W)) f
          (fun w ↦ hf (ι v w)) (d v)) '' ℬ) ↔
      φ.IsWeaklyFunctorial ι I 𝒜 ℬ := by
  simp only [isWeaklyFunctorial_iff, Set.forall_mem_image, Set.exists_mem_image,
    isWeakTransfer_congr_iff]

/-- **Weak functoriality and pull-back**: weak functoriality along the pull-back of `φ` along
`κ : W → Q` is weak functoriality along `φ`. -/
@[simp]
theorem isWeaklyFunctorial_comap_iff {Q : Type*} [Group Q] [TopologicalSpace Q] {σ : Q →* Aut A}
    {τ : Q →* Aut B} {φ : LHom σ τ} {κ : W →ₜ* Q} {ι' : ∀ v, Wl v →ₜ* Q}
    (hι : ∀ v w, ι' v w = κ (ι v w)) {𝒜 : Set (∀ v, LocalClasses σ (ι' v : Wl v →* Q) (I v) E)}
    {ℬ : Set (∀ v, LocalClasses τ (ι' v : Wl v →* Q) (I v) E)} :
    (φ.comap κ).IsWeaklyFunctorial ι I
        ((fun c v ↦ (c v).comap (κ := (κ : W →* Q)) (hι v)) '' 𝒜)
        ((fun d v ↦ (d v).comap (κ := (κ : W →* Q)) (hι v)) '' ℬ) ↔
      φ.IsWeaklyFunctorial ι' I 𝒜 ℬ := by
  simp only [isWeaklyFunctorial_iff, Set.forall_mem_image, Set.exists_mem_image,
    isWeakTransfer_comap_iff]

end Places

end LHom

end TauCeti.Langlands
