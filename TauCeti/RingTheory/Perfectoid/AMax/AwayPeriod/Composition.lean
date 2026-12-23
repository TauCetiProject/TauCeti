/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Action

/-!
# Composition of Frobenius followed by an action on the localized period ring

Adapted from the scalar part of `New.Period.linearFrob_mul` in
`src/Lib/PadicHodge/Crystalline/Regularity.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.Perfectoid.BMaxAwayPeriod

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] {G : Type*} [Monoid G] [MulSemiringAction G S] {ε : S}
  (hG : ∀ g : G, g • xi p ε ∈ Ideal.span {(p : WittVector p S), xi p ε})
  (ht : ∀ g : G, IsUnit (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
    (BMaxPlus.mapMonoidHom hG g (toBMaxPlus p ε (bCrisPlusPeriod p ε)))))

/-- On `B_max`, composing two Frobenius powers followed by group actions adds the Frobenius
degrees and multiplies the group elements. -/
theorem frobenius_pow_comp_mapMonoidHom_comp (s t : G) (m n : ℕ) :
    ((frobenius p ε ^ m).comp (mapMonoidHom hG ht s)).comp
        ((frobenius p ε ^ n).comp (mapMonoidHom hG ht t)) =
      (frobenius p ε ^ (m + n)).comp (mapMonoidHom hG ht (s * t)) := by
  let F := frobenius p ε
  let a := mapMonoidHom hG ht
  have h : Commute F (a s) := RingHom.ext (frobenius_mapMonoidHom hG ht s)
  simp only [← RingHom.mul_def]
  change (F ^ m * a s) * (F ^ n * a t) = F ^ (m + n) * a (s * t)
  rw [map_mul, pow_add]
  calc
    _ = F ^ m * ((a s * F ^ n) * a t) := by simp only [mul_assoc]
    _ = F ^ m * ((F ^ n * a s) * a t) :=
      congrArg (fun x ↦ F ^ m * (x * a t)) (h.symm.pow_right n).eq
    _ = _ := by simp only [mul_assoc]

end TauCeti.Perfectoid.BMaxAwayPeriod

#lint only simpNF unusedArguments
