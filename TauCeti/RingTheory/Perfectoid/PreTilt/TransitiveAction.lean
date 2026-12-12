/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

/-!
# Transitivity of compact families of homomorphisms on the tilt

Let `A` and `B` be `p`-adically complete commutative rings with `p` non-unit, and let `C` be a
compact subset of a topological space `G` indexing ring homomorphisms `φ g : A →+* B`. To find a
single `g ∈ C` whose induced tilt homomorphism `PreTilt.map p (φ g)` carries `u : PreTilt A p`
to `v : PreTilt B p`, it suffices that at every level `n : ℕ` the set of `g ∈ C` sending the
untilt of `(frobeniusEquiv.symm^[n]) u` to that of `(frobeniusEquiv.symm^[n]) v` is closed and
nonempty (`TauCeti.PreTilt.exists_mem_map_eq_of_forall_exists_mem_untilt_eq`): because raising
the `(n + 1)`-st untilt root to the `p`-th power recovers the `n`-th untilt root, these sets form
a decreasing sequence of nonempty closed subsets of a compact set, so their intersection is
nonempty.

When `A` embeds via an injective ring homomorphism `j : A →+* K` alongside a map `ι : F → K`
(for instance `O_C ↪ ℂ_p ← ℚ_p^alg`) and `C` acts transitively on the `(p ^ n * e)`-th roots of
`π : F` in `F` for every `n : ℕ`, lifting the `p ^ n`-th roots of `j u.untilt` and `j v.untilt`
to `F` produces a single `g ∈ C` mapping `u` to `v` in `PreTilt A p`
(`TauCeti.PreTilt.exists_mem_map_eq_of_transitive`) and `[u]` to `[v]` in
`WittVector p (PreTilt A p)` (`TauCeti.WittVector.exists_mem_map_teichmuller_eq_of_transitive`).
Taking `v = ε ^ l * u` for `ε : PreTilt A p` with `ε.untilt = 1` yields a `g ∈ C` sending `u` to
`ε ^ l * u` and `[u]` to `[ε] ^ l * [u]`
(`TauCeti.PreTilt.exists_mem_map_eq_pow_mul_of_untilt_eq_one`,
`TauCeti.WittVector.exists_mem_map_teichmuller_eq_pow_mul_of_untilt_eq_one`).

## Main results

* `TauCeti.PreTilt.exists_mem_map_eq_of_forall_exists_mem_untilt_eq`: compactness descent from
  finite-level matching of untilt `p ^ n`-th roots to matching on `PreTilt`.
* `TauCeti.PreTilt.exists_mem_map_eq_of_transitive`: transitivity of a compact family on
  `(p ^ n * e)`-th roots of `π` in `F` lifts to `PreTilt A p`.
* `TauCeti.PreTilt.exists_mem_map_eq_pow_mul_of_untilt_eq_one`: specialization to `v = ε ^ l * u`
  when `ε.untilt = 1`.
* `TauCeti.WittVector.exists_mem_map_teichmuller_eq_of_transitive`: corresponding transitivity on
  Teichmüller lifts in `WittVector p (PreTilt A p)`.
* `TauCeti.WittVector.exists_mem_map_teichmuller_eq_pow_mul_of_untilt_eq_one`: specialization of
  the Teichmüller transitivity statement to `ε ^ l * u`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progress in Mathematics 253, Birkhäuser,
  2006, §1.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/KummerChartExistence.lean` (`New.Lift.exists_smul_teichmuller_eq` and
`New.Lift.Chart.exists_smul_z_eq_of_transitive`).
-/

public section

open Ideal

namespace TauCeti

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]
  {G : Type*} [TopologicalSpace G]

namespace PreTilt

/-- Let `C` be a compact subset of a topological space `G` indexing ring homomorphisms
`φ g : A →+* B`, and let `u : PreTilt A p` and `v : PreTilt B p`. If for every `n : ℕ` the set of
`g ∈ C` sending the untilt of `(frobeniusEquiv.symm^[n]) u` to that of
`(frobeniusEquiv.symm^[n]) v` is closed and nonempty, then some `g ∈ C` satisfies
`PreTilt.map p (φ g) u = v`. -/
theorem exists_mem_map_eq_of_forall_exists_mem_untilt_eq
    {B : Type*} [CommRing B] [Fact ¬IsUnit (p : B)] [IsAdicComplete (span {(p : B)}) B]
    {C : Set G} (hC : IsCompact C)
    (φ : G → A →+* B) {u : _root_.PreTilt A p} {v : _root_.PreTilt B p}
    (hclosed : ∀ n : ℕ,
      IsClosed (C ∩ {g | φ g (((frobeniusEquiv (_root_.PreTilt A p) p).symm^[n] u).untilt) =
        ((frobeniusEquiv (_root_.PreTilt B p) p).symm^[n] v).untilt}))
    (hex : ∀ n : ℕ, ∃ g ∈ C,
      φ g (((frobeniusEquiv (_root_.PreTilt A p) p).symm^[n] u).untilt) =
        ((frobeniusEquiv (_root_.PreTilt B p) p).symm^[n] v).untilt) :
    ∃ g ∈ C, _root_.PreTilt.map p (φ g) u = v := by
  let X : ℕ → Set G := fun n ↦
    C ∩ {g | φ g (((frobeniusEquiv (_root_.PreTilt A p) p).symm^[n] u).untilt) =
      ((frobeniusEquiv (_root_.PreTilt B p) p).symm^[n] v).untilt}
  have hanti : ∀ n, X (n + 1) ⊆ X n := fun n g ⟨hgC, hgn⟩ ↦ by
    refine ⟨hgC, ?_⟩
    simp only [Set.mem_ofPred_eq] at hgn ⊢
    rw [← _root_.PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow u n,
      ← _root_.PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow v n, map_pow, hgn]
  have hne : ∀ n, (X n).Nonempty := fun n ↦ by
    obtain ⟨g, hgC, hgn⟩ := hex n
    exact ⟨g, hgC, hgn⟩
  have hcomp0 : IsCompact (X 0) := hC.of_isClosed_subset (hclosed 0) Set.inter_subset_left
  obtain ⟨g, hg⟩ := Set.nonempty_iInter.mp
    (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed X hanti hne hcomp0 hclosed)
  refine ⟨g, (hg 0).left, _root_.PreTilt.ext fun n ↦ ?_⟩
  rw [_root_.PreTilt.coeff_map, _root_.PreTilt.coeff_eq_mk_untilt_iterate,
    _root_.PreTilt.coeff_eq_mk_untilt_iterate, ModP.map_mk, (hg n).right]

end PreTilt

section RootTower

variable {K F : Type*} [Semiring K] [Pow F ℕ]
  {C : Set G} (hC : IsCompact C)
  (j : A →+* K) (hj : Function.Injective j) (ι : F → K)
  (φA : G → A →+* A) (φF : G → F → F)
  (hcompat : ∀ g ∈ C, ∀ (a : F) (b : A), ι a = j b → ι (φF g a) = j (φA g b))
  {u : _root_.PreTilt A p} {π : F} {e : ℕ} (hu : j u.untilt ^ e = ι π)
  (hlift : ∀ (n : ℕ) (y : K), y ^ (p ^ n * e) = ι π → ∃ x : F, x ^ (p ^ n * e) = π ∧ ι x = y)
  (htrans : ∀ (n : ℕ) {x y : F},
    x ^ (p ^ n * e) = π → y ^ (p ^ n * e) = x ^ (p ^ n * e) → ∃ g ∈ C, φF g x = y)
  (hclosed : ∀ (a : F) (y : K), IsClosed (C ∩ {g | ι (φF g a) = y}))

include hC hj hcompat hu hlift htrans hclosed

namespace PreTilt

/-- Let `j : A →+* K` be injective, `ι : F → K` a map, and `C` a compact subset of `G` acting on
`A` by ring endomorphisms `φA g` and on `F` by functions `φF g` compatible with `j` and `ι` on `C`.
Suppose `u, v : PreTilt A p`, `π : F`, and `e : ℕ` satisfy `j u.untilt ^ e = ι π` and
`j v.untilt ^ e = j u.untilt ^ e`. If every `(p ^ n * e)`-th root of `ι π` in `K` lifts to a
`(p ^ n * e)`-th root of `π` in `F`, `C` acts transitively on the `(p ^ n * e)`-th roots of `π` in
`F` for every `n : ℕ`, and the fiber `{g ∈ C | ι (φF g a) = y}` is closed for all `a : F` and
`y : K`, then some `g ∈ C` satisfies `PreTilt.map p (φA g) u = v`. -/
theorem exists_mem_map_eq_of_transitive {v : _root_.PreTilt A p}
    (hv : j v.untilt ^ e = j u.untilt ^ e) :
    ∃ g ∈ C, _root_.PreTilt.map p (φA g) u = v := by
  have hpow (w : _root_.PreTilt A p) (hw : j w.untilt ^ e = ι π) (n : ℕ) :
      j (((frobeniusEquiv (_root_.PreTilt A p) p).symm^[n] w).untilt) ^ (p ^ n * e) = ι π := by
    rw [pow_mul, ← map_pow, _root_.PreTilt.untilt_iterate_frobeniusEquiv_symm_pow, hw]
  refine exists_mem_map_eq_of_forall_exists_mem_untilt_eq hC φA (fun n ↦ ?_) (fun n ↦ ?_)
  · obtain ⟨a, -, ha⟩ := hlift n _ (hpow u hu n)
    have hset :
        C ∩ {g | φA g (((frobeniusEquiv (_root_.PreTilt A p) p).symm^[n] u).untilt) =
          ((frobeniusEquiv (_root_.PreTilt A p) p).symm^[n] v).untilt} =
        C ∩ {g | ι (φF g a) = j (((frobeniusEquiv (_root_.PreTilt A p) p).symm^[n] v).untilt)} := by
      ext g
      refine ⟨fun ⟨hgC, hgn⟩ ↦ ⟨hgC, ?_⟩, fun ⟨hgC, hgn⟩ ↦ ⟨hgC, ?_⟩⟩
      · simp only [Set.mem_ofPred_eq] at hgn ⊢
        rw [hcompat g hgC a _ ha, hgn]
      · simp only [Set.mem_ofPred_eq] at hgn ⊢
        exact hj ((hcompat g hgC a _ ha).symm.trans hgn)
    rw [hset]
    exact hclosed a _
  · obtain ⟨a, ha_pow, ha⟩ := hlift n _ (hpow u hu n)
    obtain ⟨b, hb_pow, hb⟩ := hlift n _ (hpow v (hv.trans hu) n)
    obtain ⟨g, hgC, hg⟩ := htrans n ha_pow (hb_pow.trans ha_pow.symm)
    refine ⟨g, hgC, hj ?_⟩
    rw [← hcompat g hgC a _ ha, hg, hb]

/-- Specialization of `TauCeti.PreTilt.exists_mem_map_eq_of_transitive` to `v = ε ^ l * u` where
`ε : PreTilt A p` has `ε.untilt = 1`: under the same hypotheses on `C`, `j`, `ι`, `φA`, `φF`,
`u`, `π`, and `e`, for every `l : ℕ` some `g ∈ C` satisfies
`PreTilt.map p (φA g) u = ε ^ l * u`. -/
theorem exists_mem_map_eq_pow_mul_of_untilt_eq_one {ε : _root_.PreTilt A p} (hε : ε.untilt = 1)
    (l : ℕ) :
    ∃ g ∈ C, _root_.PreTilt.map p (φA g) u = ε ^ l * u := by
  refine exists_mem_map_eq_of_transitive hC j hj ι φA φF hcompat hu hlift htrans hclosed ?_
  rw [map_mul, map_pow, hε, one_pow, one_mul]

end PreTilt

namespace WittVector

/-- Under the hypotheses of `TauCeti.PreTilt.exists_mem_map_eq_of_transitive`, some `g ∈ C` maps
the Teichmüller lift `WittVector.teichmuller p u` to `WittVector.teichmuller p v`. -/
theorem exists_mem_map_teichmuller_eq_of_transitive {v : _root_.PreTilt A p}
    (hv : j v.untilt ^ e = j u.untilt ^ e) :
    ∃ g ∈ C,
      _root_.WittVector.map (_root_.PreTilt.map p (φA g)) (_root_.WittVector.teichmuller p u) =
      _root_.WittVector.teichmuller p v := by
  obtain ⟨g, hgC, hmap⟩ :=
    PreTilt.exists_mem_map_eq_of_transitive hC j hj ι φA φF hcompat hu hlift htrans hclosed hv
  exact ⟨g, hgC, by rw [_root_.WittVector.map_teichmuller, hmap]⟩

/-- Under the hypotheses of `TauCeti.PreTilt.exists_mem_map_eq_pow_mul_of_untilt_eq_one`, for
every `l : ℕ` some `g ∈ C` sends `WittVector.teichmuller p u` to
`WittVector.teichmuller p ε ^ l * WittVector.teichmuller p u`. -/
theorem exists_mem_map_teichmuller_eq_pow_mul_of_untilt_eq_one {ε : _root_.PreTilt A p}
    (hε : ε.untilt = 1) (l : ℕ) :
    ∃ g ∈ C,
      _root_.WittVector.map (_root_.PreTilt.map p (φA g)) (_root_.WittVector.teichmuller p u) =
      _root_.WittVector.teichmuller p ε ^ l * _root_.WittVector.teichmuller p u := by
  obtain ⟨g, hgC, hmap⟩ :=
    PreTilt.exists_mem_map_eq_pow_mul_of_untilt_eq_one hC j hj ι φA φF hcompat hu hlift htrans
      hclosed hε l
  exact ⟨g, hgC, by rw [_root_.WittVector.map_teichmuller, hmap, map_mul, map_pow]⟩

end WittVector

end RootTower

end TauCeti

end
