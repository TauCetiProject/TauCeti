/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.FiniteAdeleRing
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import Mathlib.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Weak base change of representations of `GL_n(𝔸ᶠ)`

Let `O ⊆ O'` be an integral extension of Dedekind domains with finite residue fields and with
fraction fields `F` and `F'`, for example the rings of integers of an extension of number fields. A
representation `π'` of `GL_n` over the finite adeles of `F'` is a *weak base change* of a
representation `π` of `GL_n` over the finite adeles of `F` if, for almost all places `w` of `F'`,
with `v` the place of `F` below `w` and `f` the residue degree of `w` over `v`,

* the component of `π` at `v` has a Satake parameter `t_v`, and
* the component of `π'` at `w` has the Satake parameter `t_v ^ f`.

The `f`-th power is the restriction of an unramified parameter to the Weil group of `F'_w`: a
Frobenius element at `w` is the `f`-th power of a Frobenius element at `v`, up to inertia. Base
change for `GL_n` predicts that every automorphic representation has an automorphic weak base
change. Here `π` and `π'` are arbitrary representations, and nothing is claimed about the existence
of `π'`.

## Main definitions

* `Representation.IsWeakBaseChange`: weak base change.

## Main results

* `Representation.isWeakBaseChange_iff_forall_under_eq`: weak base change as a condition on almost
  all places `v` of `F` and all places `w` above `v`.
* `Representation.IsWeakBaseChange.eventually_isConj`: a weak base change is unique at almost all
  places, up to conjugation of the Satake parameters.
* `Representation.isWeakBaseChange_self_iff`: for `F' = F`, a representation is a weak base change
  of itself exactly if it has Satake parameters at almost all places.
* `Representation.IsWeakBaseChange.trans`, `Representation.IsWeakBaseChange.trans_iff`: weak base
  change in towers.
* `Representation.IsWeakBaseChange.eventually_isConj_of_under_eq`: at almost all places `w` of
  `F'`, the Satake parameters of a weak base change at `w` are conjugate to those at every place
  above the same place of `F` with the same residue degree. For a Galois extension the condition on
  the residue degree can be dropped
  (`Representation.IsWeakBaseChange.eventually_isConj_of_isGaloisGroup`).

## References

* J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Chapter 3.
* R. P. Langlands, *Base change for GL(2)*.
-/

public section

open Filter IsDedekindDomain Matrix

namespace Representation

variable {O O' O'' F F' F'' : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O]
  [CommRing O'] [IsDedekindDomain O'] [Ring.HasFiniteQuotients O']
  [CommRing O''] [IsDedekindDomain O''] [Ring.HasFiniteQuotients O'']
  [Field F] [Algebra O F] [IsFractionRing O F] [Field F'] [Algebra O' F'] [IsFractionRing O' F']
  [Field F''] [Algebra O'' F''] [IsFractionRing O'' F'']
  [Algebra O O'] [Algebra.IsIntegral O O'] [Algebra O' O''] [Algebra.IsIntegral O' O'']
  [Algebra O O''] [Algebra.IsIntegral O O''] [IsScalarTower O O' O'']
  {V V' V'' U U' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V''] [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  {n : ℕ}

/-- **Weak base change.** The representation `π'` of `GL_n(𝔸_{F'}ᶠ)` is a weak base change of the
representation `π` of `GL_n(𝔸_Fᶠ)` if, for almost all places `w` of `F'`, there is a Satake
parameter `t` of `π` at the place of `F` below `w` such that `t ^ f` is a Satake parameter of `π'`
at `w`, where `f` is the residue degree of `w`. -/
def IsWeakBaseChange (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V)
    (π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O' F')) V') : Prop :=
  ∀ᶠ w : HeightOneSpectrum O' in cofinite, ∃ t, π.HasSatakeParameterAt (w.under O) t ∧
    π'.HasSatakeParameterAt w (t ^ w.asIdeal.inertiaDeg O)

variable {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O' F')) V'}
  {π'' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O'' F'')) V''}

/-- The definition of a weak base change. -/
theorem isWeakBaseChange_iff :
    π.IsWeakBaseChange π' ↔ ∀ᶠ w : HeightOneSpectrum O' in cofinite,
      ∃ t, π.HasSatakeParameterAt (w.under O) t ∧
        π'.HasSatakeParameterAt w (t ^ w.asIdeal.inertiaDeg O) :=
  .rfl

/-- **The choice of the Satake parameters of `π` does not matter**: `π'` is a weak base change of
`π` exactly if, for almost all places `w` of `F'`, `π` has a Satake parameter at the place below `w`
and the `f`-th power of every such parameter is a Satake parameter of `π'` at `w`. -/
theorem isWeakBaseChange_iff_forall :
    π.IsWeakBaseChange π' ↔
      (∀ᶠ w : HeightOneSpectrum O' in cofinite, ∃ t, π.HasSatakeParameterAt (w.under O) t) ∧
        ∀ᶠ w : HeightOneSpectrum O' in cofinite, ∀ t, π.HasSatakeParameterAt (w.under O) t →
          π'.HasSatakeParameterAt w (t ^ w.asIdeal.inertiaDeg O) := by
  rw [isWeakBaseChange_iff, ← eventually_and]
  exact eventually_congr <| .of_forall fun w ↦
    ⟨fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, fun t' ht' ↦ h.congr_isConj ((ht.isConj ht').pow _)⟩,
      fun ⟨⟨t, ht⟩, h⟩ ↦ ⟨t, ht, h t ht⟩⟩

/-- **Weak base change in terms of the places of `F`**: `π'` is a weak base change of `π` exactly
if, for almost all places `v` of `F`, every place `w` of `F'` above `v` satisfies the condition on
Satake parameters. -/
theorem isWeakBaseChange_iff_forall_under_eq [FaithfulSMul O O'] :
    π.IsWeakBaseChange π' ↔ ∀ᶠ v : HeightOneSpectrum O in cofinite, ∀ w : HeightOneSpectrum O',
      w.under O = v → ∃ t, π.HasSatakeParameterAt v t ∧
        π'.HasSatakeParameterAt w (t ^ w.asIdeal.inertiaDeg O) := by
  rw [isWeakBaseChange_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- The exceptional `v` are the images of the exceptional `w`.
    rw [eventually_cofinite] at h ⊢
    refine (h.image (HeightOneSpectrum.under O)).subset fun v hv ↦ ?_
    obtain ⟨w, rfl, hw⟩ := by simpa using hv
    exact ⟨w, by simpa using hw, rfl⟩
  · filter_upwards [(HeightOneSpectrum.tendsto_under_cofinite O O').eventually h] with w h
    exact h w rfl

/-- A weak base change has Satake parameters at almost all places. -/
theorem IsWeakBaseChange.eventually_exists_hasSatakeParameterAt (h : π.IsWeakBaseChange π') :
    ∀ᶠ w in cofinite, ∃ s, π'.HasSatakeParameterAt w s :=
  (isWeakBaseChange_iff.1 h).mono fun _ ⟨_, _, h⟩ ↦ ⟨_, h⟩

/-- A representation with a weak base change has Satake parameters at almost all places. -/
theorem IsWeakBaseChange.eventually_exists_hasSatakeParameterAt_left [FaithfulSMul O O']
    (h : π.IsWeakBaseChange π') : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t := by
  filter_upwards [isWeakBaseChange_iff_forall_under_eq.1 h] with v hv
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective O O' v
  obtain ⟨t, ht, -⟩ := hv w hw
  exact ⟨t, ht⟩

/-- **A weak base change is unique at almost all places**: the Satake parameters of two weak base
changes of `π` are conjugate at almost all places. -/
theorem IsWeakBaseChange.eventually_isConj
    {ρ : Representation ℂ (GL (Fin n) (FiniteAdeleRing O' F')) U'}
    (h : π.IsWeakBaseChange π') (h' : π.IsWeakBaseChange ρ) :
    ∀ᶠ w in cofinite, ∀ s s', π'.HasSatakeParameterAt w s → ρ.HasSatakeParameterAt w s' →
      IsConj s s' := by
  filter_upwards [isWeakBaseChange_iff.1 h, (isWeakBaseChange_iff_forall.1 h').2]
    with w ⟨t, ht, h⟩ h' s s' hs hs'
  exact (hs.isConj h).trans ((h' t ht).isConj hs')

/-- **Weak base change is invariant under isomorphism** of the two representations. -/
theorem isWeakBaseChange_congr {ρ : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) U}
    {ρ' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O' F')) U'} (e : π.Equiv ρ)
    (e' : π'.Equiv ρ') : π.IsWeakBaseChange π' ↔ ρ.IsWeakBaseChange ρ' := by
  simp only [isWeakBaseChange_iff, e.hasSatakeParameterAt_iff, e'.hasSatakeParameterAt_iff]

/-- **The trivial extension**: `π` is a weak base change of itself exactly if it has Satake
parameters at almost all places. -/
@[simp]
theorem isWeakBaseChange_self_iff :
    π.IsWeakBaseChange π ↔ ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t := by
  rw [isWeakBaseChange_iff]
  refine eventually_congr <| .of_forall fun v ↦ exists_congr fun t ↦ ?_
  have hv : v.under O = v := HeightOneSpectrum.ext (Ideal.under_self _)
  rw [hv, Ideal.inertiaDeg_eq_one_of_surjective (S := O) Function.surjective_id, pow_one, and_self]

/-- **Weak base change in towers.** Let `π'` be a weak base change of `π` from `F` to `F'`. Then a
representation is a weak base change of `π` from `F` to `F''` exactly if it is a weak base change of
`π'` from `F'` to `F''`. -/
theorem IsWeakBaseChange.trans_iff [FaithfulSMul O' O''] (h : π.IsWeakBaseChange π') :
    π.IsWeakBaseChange π'' ↔ π'.IsWeakBaseChange π'' := by
  have h' := (HeightOneSpectrum.tendsto_under_cofinite O' O'').eventually
    ((isWeakBaseChange_iff.1 h).and (isWeakBaseChange_iff_forall.1 h).2)
  have hpow (u : HeightOneSpectrum O'') (t : GL (Fin n) ℂ) :
      (t ^ (u.under O').asIdeal.inertiaDeg O) ^ u.asIdeal.inertiaDeg O' =
        t ^ u.asIdeal.inertiaDeg O := by
    rw [← pow_mul, ← Ideal.inertiaDeg_tower]
  rw [isWeakBaseChange_iff_forall, isWeakBaseChange_iff_forall, ← eventually_and, ← eventually_and]
  refine eventually_congr ?_
  filter_upwards [h'] with u ⟨⟨t, ht, ht'⟩, h⟩
  rw [HeightOneSpectrum.under_under] at ht h
  refine ⟨fun hu ↦ ⟨⟨_, ht'⟩, fun s hs ↦ ?_⟩, fun hu ↦ ⟨⟨t, ht⟩, fun s hs ↦ ?_⟩⟩
  · exact (hpow u t ▸ hu.2 t ht).congr_isConj ((ht'.isConj hs).pow _)
  · exact hpow u s ▸ hu.2 _ (h s hs)

/-- **Weak base change is transitive.** -/
theorem IsWeakBaseChange.trans [FaithfulSMul O' O''] (h : π.IsWeakBaseChange π')
    (h' : π'.IsWeakBaseChange π'') : π.IsWeakBaseChange π'' :=
  h.trans_iff.2 h'

/-- **The Satake parameters of a weak base change depend only on the place below and the residue
degree**: for almost all places `w` of `F'`, the Satake parameters of a weak base change of `π` at
`w` are conjugate to those at every place `w'` above the same place of `F` that has the same residue
degree. So a representation of `GL_n(𝔸_{F'}ᶠ)` without this property is no weak base change. -/
theorem IsWeakBaseChange.eventually_isConj_of_under_eq [FaithfulSMul O O']
    (h : π.IsWeakBaseChange π') :
    ∀ᶠ w : HeightOneSpectrum O' in cofinite, ∀ w' : HeightOneSpectrum O',
      w'.under O = w.under O → w'.asIdeal.inertiaDeg O = w.asIdeal.inertiaDeg O →
        ∀ s s', π'.HasSatakeParameterAt w s → π'.HasSatakeParameterAt w' s' → IsConj s s' := by
  filter_upwards [(HeightOneSpectrum.tendsto_under_cofinite O O').eventually
    (isWeakBaseChange_iff_forall_under_eq.1 h)]
    with w h w' hw hf s s' hs hs'
  obtain ⟨t, ht, hst⟩ := h w rfl
  obtain ⟨t', ht', hst'⟩ := h w' hw
  rw [hf] at hst'
  exact ((hs.isConj hst).trans ((ht.isConj ht').pow _)).trans (hst'.isConj hs')

/-- **The Satake parameters of a weak base change to a Galois extension.** Let `O'` be Galois over
`O` with finite group `G`, for example the ring of integers of a Galois extension `L/K` of number
fields with `G = Gal(L/K)`. For almost all places `w` of `F'`, the Satake parameters of a weak base
change at `w` are conjugate to those at every place above the same place of `F`. This is a necessary
condition for a representation of `GL_n(𝔸_{F'}ᶠ)` to be a weak base change from `F`. -/
theorem IsWeakBaseChange.eventually_isConj_of_isGaloisGroup [FaithfulSMul O O'] (G : Type*)
    [Group G] [Finite G] [MulSemiringAction G O'] [IsGaloisGroup G O O']
    (h : π.IsWeakBaseChange π') :
    ∀ᶠ w : HeightOneSpectrum O' in cofinite, ∀ w' : HeightOneSpectrum O',
      w'.under O = w.under O →
        ∀ s s', π'.HasSatakeParameterAt w s → π'.HasSatakeParameterAt w' s' → IsConj s s' := by
  filter_upwards [h.eventually_isConj_of_under_eq] with w h w' hw
  have := HeightOneSpectrum.under_eq_iff_liesOver.1 hw
  exact h w' hw (Ideal.inertiaDeg_eq_of_isGaloisGroup (w.under O).asIdeal _ _ G)

end Representation
