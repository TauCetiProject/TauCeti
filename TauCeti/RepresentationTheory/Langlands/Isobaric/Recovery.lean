/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.RepresentationTheory.Langlands.EvalIsobaricTwists

import TauCeti.Data.Multiset.Filter

/-!
# Recovering local blocks from isobaric spectra

For unitary local eigenvalues the norm determines the doubled twist exponent.
At a single place distinct global constituents can coincide. We recover their
local values together with block lengths and total multiplicities, as in
the string decomposition of Mok, §2.3, (2.3.6). For families of degree-one
constituents this reduces determination at almost all places to exactly the
untwisted case. No temperedness assertion for higher degrees is used.
-/

public section

namespace TauCeti.Langlands

open Multiset Filter

variable {r : ℂ}

/-- At a nonzero scale `r` with `‖r‖ ≠ 1`, a spectrum of twists of unit circle values
determines the multiset of local blocks. -/
theorem evalIsobaricTwists_circle_injective (hr : r ≠ 0) (hu : ‖r‖ ≠ 1) :
    Function.Injective (evalIsobaricTwists (fun z : Circle => (z : ℂ)) r) := by
  intro s t h
  rw [evalIsobaricTwists_def, evalIsobaricTwists_def] at h
  exact isobaricTwists_injective (Multiset.map_injective (Circle.coe_mul_zpow_injective hr hu) h)

/-- At a nonzero scale `r` with `‖r‖ ≠ 1`, two spectra of twists of unit circle values
agree exactly when the local values and block lengths agree with multiplicity. -/
@[simp] theorem evalIsobaricTwists_circle_eq_iff {α β : Type*} (hr : r ≠ 0) (hu : ‖r‖ ≠ 1)
    (e : α → Circle) (f : β → Circle) (s : Multiset (α × ℕ)) (t : Multiset (β × ℕ)) :
    evalIsobaricTwists (fun a => (e a : ℂ)) r s =
      evalIsobaricTwists (fun b => (f b : ℂ)) r t ↔
    s.map (Prod.map e id) = t.map (Prod.map f id) := by
  rw [← (evalIsobaricTwists_circle_injective hr hu).eq_iff,
    evalIsobaricTwists_map, evalIsobaricTwists_map]
  simp only [Function.comp_def]

/-- For unitary degree-one constituents, determination of blocks from spectra at almost
all places is equivalent to strong multiplicity one for untwisted sums. The scales must
be nonzero and have norm different from one at almost all places. -/
theorem eq_of_eventually_evalIsobaricTwists_eq_iff_eq_of_eventually_map_eq
    {α ι : Type*} {l : Filter ι}
    (e : ι → α → Circle) {r : ι → ℂ}
    (hr : ∀ᶠ v in l, r v ≠ 0 ∧ ‖r v‖ ≠ 1) :
    (∀ s t : Multiset (α × ℕ), (∀ᶠ v in l,
      evalIsobaricTwists (fun a => (e v a : ℂ)) (r v) s =
      evalIsobaricTwists (fun a => (e v a : ℂ)) (r v) t) → s = t) ↔
    ∀ a b : Multiset α, (∀ᶠ v in l, a.map (e v) = b.map (e v)) → a = b := by
  constructor
  · intro h a b hab
    let tag : α → α × ℕ := fun x => (x, 0)
    apply Multiset.map_injective (f := tag) (Function.LeftInverse.injective
      (show Function.LeftInverse Prod.fst tag from fun _ => rfl))
    apply h
    filter_upwards [hr, hab] with v hv he
    apply (evalIsobaricTwists_circle_eq_iff hv.1 hv.2 (e v) (e v) _ _).mpr
    simpa only [tag, Multiset.map_map, Function.comp_def, Prod.map_apply, id_eq] using
      congrArg (Multiset.map fun x => (x, (0 : ℕ))) he
  intro hsep s t h
  classical
  refine Multiset.ext.2 ?_
  rintro ⟨a, n⟩
  rw [← count_map_fst_filter_snd_eq, ← count_map_fst_filter_snd_eq]
  congr 1
  apply hsep
  filter_upwards [hr, h] with v hv he
  have hm := (evalIsobaricTwists_circle_eq_iff hv.1 hv.2 (e v) (e v) s t).mp he
  have hn := congrArg (fun m : Multiset (Circle × ℕ) =>
    (m.filter (·.2 = n)).map Prod.fst) hm
  simpa only [filter_map, Multiset.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
    using hn

end TauCeti.Langlands
