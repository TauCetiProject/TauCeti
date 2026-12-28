/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import TauCeti.Order.Essential
public import TauCeti.RingTheory.CompositionSeries.Additivity
public import TauCeti.RingTheory.SimpleModule.Socle
import TauCeti.Algebra.Module.Submodule.Essential
import TauCeti.RingTheory.SimpleModule.Essential

/-!
# The largest extension of a submodule preserving multiplicities

Let `M` be a module of finite length, `p` a submodule of `M` and `T i` a family of modules.  Among
the submodules `q` of `M` containing `p` in which every `T i` occurs exactly as often as in `p`,
there is a largest one, `TauCeti.multiplicityPreservingExtension T p`: by the modular law for
Jordan-Hölder multiplicities these submodules are closed under sums.  Equivalently, `q ⧸ p` is the
largest submodule of `M ⧸ p` without a composition factor isomorphic to some `T i`.  If the `T i`
are simple, that submodule is the cotrace of `M ⧸ p` along their injective envelopes, by
`TauCeti.Module.le_cotraceFamily_iff_jordanHolderMultiplicity`; the definition here needs no choice
of envelopes.

The case of interest is that of an injective envelope `M` of a semisimple module `p`, with a family
`T` of simple modules containing those of `p`.  The result is then the largest module with socle `p`
in which the simple modules `T i` do not occur again above the socle.  Over the group algebra of
`GL₂` of a finite field this is how Breuil and Paškūnas attach a module to a finite set of weights;
see `TauCeti/Algebra/Module/Injective/Envelope/Diamond.lean`.

The construction is functorial: a linear map carrying `p` into `q` carries the extension of `p` into
that of `q`.  In an injective module it follows that the extension of the sum of a nonempty finite
family of independent submodules is the sum of their extensions.  The extensions themselves need not
be independent: for the empty family `T`, each of them is all of `M`.  For the same reason the empty
sum is excluded, since the extension of `⊥` need not be `⊥`.

## Main definitions

* `TauCeti.multiplicityPreservingExtension`: the largest submodule containing `p` in which each
  `T i` has the same multiplicity as in `p`.

## Main results

* `TauCeti.le_multiplicityPreservingExtension_iff_of_le`: the universal property for submodules
  containing `p`, and `TauCeti.le_multiplicityPreservingExtension_iff` for arbitrary submodules.
* `TauCeti.mem_multiplicityPreservingExtension_iff`: membership of an element.
* `TauCeti.le_of_isAtom_of_le_multiplicityPreservingExtension`: a simple submodule of the extension
  in which some `T i` occurs is already contained in `p`.
* `TauCeti.map_multiplicityPreservingExtension_le`: functoriality.
* `TauCeti.multiplicityPreservingExtension_eq_self`: nothing is added when every simple submodule of
  `M ⧸ p` is one of the `T i`.
* `TauCeti.socle_multiplicityPreservingExtension`: if `p` is semisimple and essential in `M`,
  then it is the socle of its extension.
* `TauCeti.multiplicityPreservingExtension_iSup`: in an injective module the extension of the
  sum of a nonempty finite family of independent submodules is the sum of their extensions.

## References

* C. Breuil, V. Paškūnas, *Towards a modulo `p` Langlands correspondence for `GL₂`*,
  Mem. Amer. Math. Soc. 216 (2012), no. 1016, §13.
* C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and mod `p`
  cohomology for `GL₂`*, Invent. Math. 234 (2023), 1–128, §6.3.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] {ι : Type*} (T : ι → Type*) [∀ i, AddCommGroup (T i)]
  [∀ i, Module R (T i)]

section Basic

variable {M : Type*} [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
  {p q : Submodule R M}

/-- The largest submodule of `M` containing `p` in which every `T i` has the same Jordan-Hölder
multiplicity as in `p`. -/
noncomputable def multiplicityPreservingExtension (p : Submodule R M) : Submodule R M :=
  sSup {q | p ≤ q ∧
    ∀ i, jordanHolderMultiplicity R q (T i) = jordanHolderMultiplicity R p (T i)}

/-- The extension is the supremum of the submodules containing `p` in which every `T i` has the same
multiplicity as in `p`. -/
theorem multiplicityPreservingExtension_def (p : Submodule R M) :
    multiplicityPreservingExtension T p = sSup {q | p ≤ q ∧
      ∀ i, jordanHolderMultiplicity R q (T i) = jordanHolderMultiplicity R p (T i)} :=
  (rfl)

/-- **The defining property.** The extension `multiplicityPreservingExtension T p` is the greatest
submodule containing `p` in which every `T i` has the same multiplicity as in `p`. -/
theorem isGreatest_multiplicityPreservingExtension (p : Submodule R M) :
    IsGreatest {q | p ≤ q ∧
      ∀ i, jordanHolderMultiplicity R q (T i) = jordanHolderMultiplicity R p (T i)}
      (multiplicityPreservingExtension T p) := by
  refine ⟨isSupClosedCompact_iff_wellFoundedGT.2 inferInstance _
    ⟨p, le_rfl, fun _ ↦ rfl⟩ fun q₁ h₁ q₂ h₂ ↦ ⟨h₁.1.trans le_sup_left, fun i ↦ ?_⟩,
    fun q hq ↦ le_sSup hq⟩
  have h := q₁.jordanHolderMultiplicity_sup_add_inf (S := T i) q₂
  have hinf := jordanHolderMultiplicity_mono (S := T i) (le_inf h₁.1 h₂.1)
  have hsup := jordanHolderMultiplicity_mono (S := T i) (h₁.1.trans (le_sup_left (b := q₂)))
  have := h₁.2 i
  have := h₂.2 i
  lia

variable {T}

/-- The extension contains the submodule it extends. -/
theorem le_multiplicityPreservingExtension : p ≤ multiplicityPreservingExtension T p :=
  (isGreatest_multiplicityPreservingExtension T p).1.1

/-- Each `T i` has the same multiplicity in the extension as in the original submodule. -/
@[simp]
theorem jordanHolderMultiplicity_multiplicityPreservingExtension (i : ι) :
    jordanHolderMultiplicity R (multiplicityPreservingExtension T p) (T i) =
      jordanHolderMultiplicity R p (T i) :=
  (isGreatest_multiplicityPreservingExtension T p).1.2 i

/-- A submodule containing `p` lies in the extension of `p` exactly when every `T i` has the same
multiplicity in it as in `p`. -/
theorem le_multiplicityPreservingExtension_iff_of_le (h : p ≤ q) :
    q ≤ multiplicityPreservingExtension T p ↔
      ∀ i, jordanHolderMultiplicity R q (T i) = jordanHolderMultiplicity R p (T i) := by
  refine ⟨fun hq i ↦ le_antisymm ?_ (jordanHolderMultiplicity_mono h), fun hq ↦
    (isGreatest_multiplicityPreservingExtension T p).2 ⟨h, hq⟩⟩
  simpa using jordanHolderMultiplicity_mono (S := T i) hq

/-- An arbitrary submodule `q` lies in the extension of `p` exactly when all occurrences of the
`T i` in `q` come from `q ⊓ p`. -/
theorem le_multiplicityPreservingExtension_iff :
    q ≤ multiplicityPreservingExtension T p ↔
      ∀ i, jordanHolderMultiplicity R q (T i) =
        jordanHolderMultiplicity R (q ⊓ p : Submodule R M) (T i) := by
  rw [← sup_le_iff.trans (and_iff_left le_multiplicityPreservingExtension),
    le_multiplicityPreservingExtension_iff_of_le le_sup_right]
  refine forall_congr' fun i ↦ ?_
  have := q.jordanHolderMultiplicity_sup_add_inf (S := T i) p
  lia

/-- An element `x` lies in the extension of `p` exactly when adjoining it to `p` does not change the
multiplicity of any `T i`. -/
theorem mem_multiplicityPreservingExtension_iff {x : M} :
    x ∈ multiplicityPreservingExtension T p ↔
      ∀ i, jordanHolderMultiplicity R (p ⊔ R ∙ x : Submodule R M) (T i) =
        jordanHolderMultiplicity R p (T i) := by
  rw [← le_multiplicityPreservingExtension_iff_of_le le_sup_left, sup_le_iff,
    and_iff_right le_multiplicityPreservingExtension, Submodule.span_singleton_le_iff_mem]

/-- A simple submodule of the extension of `p` in which some `T i` occurs is contained in `p`. -/
theorem le_of_isAtom_of_le_multiplicityPreservingExtension {i : ι} (hq : IsAtom q)
    (hle : q ≤ multiplicityPreservingExtension T p)
    (hi : jordanHolderMultiplicity R q (T i) ≠ 0) : q ≤ p := by
  by_contra h
  rw [le_multiplicityPreservingExtension_iff.1 hle i, (hq.not_le_iff_disjoint.1 h).eq_bot] at hi
  exact hi (jordanHolderMultiplicity_eq_zero_of_subsingleton _)

/-- The extension depends only on the isomorphism classes of the modules `T i`. -/
theorem multiplicityPreservingExtension_congr {κ : Type*} {T' : κ → Type*}
    [∀ j, AddCommGroup (T' j)] [∀ j, Module R (T' j)]
    (h : ∀ i, ∃ j, Nonempty (T i ≃ₗ[R] T' j)) (h' : ∀ j, ∃ i, Nonempty (T' j ≃ₗ[R] T i)) :
    multiplicityPreservingExtension T p = multiplicityPreservingExtension T' p := by
  refine le_antisymm ?_ ?_ <;>
    refine (le_multiplicityPreservingExtension_iff_of_le le_multiplicityPreservingExtension).2
      fun j ↦ ?_
  · obtain ⟨i, ⟨e⟩⟩ := h' j
    simp [jordanHolderMultiplicity_congr e]
  · obtain ⟨i, ⟨e⟩⟩ := h j
    simp [jordanHolderMultiplicity_congr e]

/-- The extension is idempotent. -/
@[simp]
theorem multiplicityPreservingExtension_idem :
    multiplicityPreservingExtension T (multiplicityPreservingExtension T p) =
      multiplicityPreservingExtension T p := by
  refine le_antisymm ((le_multiplicityPreservingExtension_iff_of_le ?_).2 fun i ↦ by simp)
    le_multiplicityPreservingExtension
  exact le_multiplicityPreservingExtension.trans le_multiplicityPreservingExtension

variable (T) in
/-- **Functoriality.** A linear map carrying `p` into `q` carries the extension of `p` into the
extension of `q`. -/
theorem map_multiplicityPreservingExtension_le {N : Type*} [AddCommGroup N] [Module R N]
    [IsNoetherian R N] [IsArtinian R N] (f : M →ₗ[R] N) {q : Submodule R N} (h : p.map f ≤ q) :
    (multiplicityPreservingExtension T p).map f ≤ multiplicityPreservingExtension T q := by
  refine le_multiplicityPreservingExtension_iff.2 fun i ↦
    le_antisymm ?_ (jordanHolderMultiplicity_mono inf_le_left)
  have hD := f.jordanHolderMultiplicity_map_add_inf_ker (S := T i)
    (multiplicityPreservingExtension T p)
  have hp := f.jordanHolderMultiplicity_map_add_inf_ker (S := T i) p
  have hker := jordanHolderMultiplicity_mono (S := T i) (inf_le_inf_right (LinearMap.ker f)
    (le_multiplicityPreservingExtension (T := T) (p := p)))
  have hle := jordanHolderMultiplicity_mono (S := T i)
    (le_inf (Submodule.map_mono (f := f) (le_multiplicityPreservingExtension (T := T))) h)
  rw [jordanHolderMultiplicity_multiplicityPreservingExtension] at hD
  lia

variable (T) in
/-- The extension is monotone in the submodule. -/
@[gcongr]
theorem multiplicityPreservingExtension_mono (h : p ≤ q) :
    multiplicityPreservingExtension T p ≤ multiplicityPreservingExtension T q := by
  simpa using map_multiplicityPreservingExtension_le T LinearMap.id (p := p) (q := q) (by simpa)

variable (T) in
/-- A linear equivalence carries the extension of `p` onto the extension of the image of `p`. -/
theorem map_multiplicityPreservingExtension_equiv {N : Type*} [AddCommGroup N] [Module R N]
    [IsNoetherian R N] [IsArtinian R N] (e : M ≃ₗ[R] N) (p : Submodule R M) :
    (multiplicityPreservingExtension T p).map e.toLinearMap =
      multiplicityPreservingExtension T (p.map e.toLinearMap) := by
  refine le_antisymm (map_multiplicityPreservingExtension_le T _ le_rfl) ?_
  rw [Submodule.map_equiv_eq_comap_symm e (multiplicityPreservingExtension T p),
    ← Submodule.map_le_iff_le_comap]
  refine map_multiplicityPreservingExtension_le T e.symm.toLinearMap ?_
  rw [← Submodule.map_comp]
  simp

/-- If every simple submodule of `M ⧸ p` is isomorphic to some `T i`, then `p` is its own
extension. -/
theorem multiplicityPreservingExtension_eq_self
    (h : ∀ L : Submodule R (M ⧸ p), IsSimpleModule R L → ∃ i, Nonempty (L ≃ₗ[R] T i)) :
    multiplicityPreservingExtension T p = p := by
  refine le_antisymm ?_ le_multiplicityPreservingExtension
  suffices (multiplicityPreservingExtension T p).map p.mkQ = ⊥ by
    rwa [← LinearMap.le_ker_iff_map, Submodule.ker_mkQ] at this
  by_contra hne
  obtain ⟨L, hL, hle⟩ := (eq_bot_or_exists_atom_le _).resolve_left hne
  rw [← isSimpleModule_iff_isAtom] at hL
  obtain ⟨i, ⟨e⟩⟩ := h L hL
  have hone := jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv (T i) e
  have hmono := jordanHolderMultiplicity_mono (S := T i) hle
  have hD := p.mkQ.jordanHolderMultiplicity_map_add_inf_ker (S := T i)
    (multiplicityPreservingExtension T p)
  have hker := jordanHolderMultiplicity_mono (S := T i)
    (le_inf (le_multiplicityPreservingExtension (T := T)) p.ker_mkQ.ge)
  rw [jordanHolderMultiplicity_multiplicityPreservingExtension] at hD
  lia

variable (T) in
/-- If `p` is semisimple and essential in `M`, it is the socle of its extension. -/
theorem socle_multiplicityPreservingExtension (hp : IsEssential p) [IsSemisimpleModule R p] :
    socle R (multiplicityPreservingExtension T p) =
      p.submoduleOf (multiplicityPreservingExtension T p) := by
  have hle : p ≤ multiplicityPreservingExtension T p := le_multiplicityPreservingExtension
  refine (IsEssential.eq_socle_of_isSemisimpleModule ?_
    (.congr (Submodule.submoduleOfEquivOfLe hle))).symm
  exact hp.comap (Submodule.subtype _)

end Basic

section Injective

universe v

variable {M : Type v} [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
  [Module.Injective R M]

/-- In an injective module the extension of the sum of two disjoint submodules is the sum of their
extensions. -/
theorem multiplicityPreservingExtension_sup {p q : Submodule R M} (h : Disjoint p q) :
    multiplicityPreservingExtension T (p ⊔ q) =
      multiplicityPreservingExtension T p ⊔ multiplicityPreservingExtension T q := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (multiplicityPreservingExtension_mono T le_sup_left)
    (multiplicityPreservingExtension_mono T le_sup_right))
  -- By injectivity there is an endomorphism `f` which is the identity on `p` and zero on `q`.
  obtain ⟨f, hfp, hfq⟩ : ∃ f : M →ₗ[R] M, (∀ y ∈ p, f y = y) ∧ ∀ y ∈ q, f y = 0 := by
    have hinj : Function.Injective (q.mkQ ∘ₗ p.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, Submodule.ker_mkQ]
      exact Submodule.disjoint_iff_comap_eq_bot.1 h
    obtain ⟨g, hg⟩ := Module.Injective.out (q.mkQ ∘ₗ p.subtype) hinj p.subtype
    exact ⟨g ∘ₗ q.mkQ, fun y hy ↦ hg ⟨y, hy⟩,
      fun y hy ↦ by simp [(Submodule.Quotient.mk_eq_zero q).2 hy]⟩
  -- Then `f` maps the extension of `p ⊔ q` into that of `p`, and `1 - f` into that of `q`.
  have h₁ := map_multiplicityPreservingExtension_le T f (p := p ⊔ q) (q := p) <| by
    rw [Submodule.map_sup, sup_le_iff, Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
    exact ⟨fun y hy ↦ by simpa [hfp y hy] using hy, fun y hy ↦ by simp [hfq y hy]⟩
  have h₂ := map_multiplicityPreservingExtension_le T (LinearMap.id - f) (p := p ⊔ q)
      (q := q) <| by
    rw [Submodule.map_sup, sup_le_iff, Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
    exact ⟨fun y hy ↦ by simp [hfp y hy], fun y hy ↦ by simpa [hfq y hy] using hy⟩
  have hx' := Submodule.add_mem_sup (h₁ (Submodule.mem_map_of_mem hx))
    (h₂ (Submodule.mem_map_of_mem hx))
  simpa using hx'

/-- In an injective module the extension of the sum of a nonempty finite family of independent
submodules is the sum of their extensions. -/
theorem multiplicityPreservingExtension_iSup {κ : Type*} [Finite κ] [Nonempty κ]
    {p : κ → Submodule R M} (h : iSupIndep p) :
    multiplicityPreservingExtension T (⨆ j, p j) =
      ⨆ j, multiplicityPreservingExtension T (p j) := by
  classical
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, s.Nonempty → multiplicityPreservingExtension T (s.sup p) =
      s.sup fun j ↦ multiplicityPreservingExtension T (p j) by
    simpa [Finset.sup_univ_eq_iSup] using this _ Finset.univ_nonempty
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j s hj _ ih =>
    rw [Finset.sup_cons, Finset.sup_cons, multiplicityPreservingExtension_sup T, ih]
    exact h.supIndep' (Finset.cons j s hj) (Finset.subset_cons hj) (Finset.mem_cons_self j s) hj

end Injective

end TauCeti
