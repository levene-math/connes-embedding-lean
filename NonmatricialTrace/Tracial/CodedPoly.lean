/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Modifications copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick, Rupert Levene

This file is a modification of `MIPRE/Foundations/Tsirelson/CodedPoly.lean` of MIPRE
(https://github.com/vidick/MIPRE-formalization, commit 5926bdff5db621f44682a101007ef2fe3ae8d970,
Apache 2.0). Changes: the coded certificates, their validity predicates and the primitive
recursive checks are adapted to one measurement family and to the commutator summand. The
canonical coding of the game polynomial and of commutators is new.
-/
module

public import MIPRE.Foundations.Tsirelson.CodedPoly

@[expose] public section

/-!
# Coded certificates for a synchronous tracial game value

The semantic algebra has one PVM family, not separate commuting families. At
the coded level, both players' monomial letters occur in the integer game
polynomial. Every word is canonicalised before merged-coefficient dominance,
identifying both tags with the same generator and making word decoding injective
on the checked residual.

Certificates split into ordinary normalisation-relation ideal monomials and
scalar-linear commutator terms. Arbitrary commutators must not be allowed
surrounding words: their two-sided ideal is not killed by a tracial state.

This file adapts the coded certificates of `MIPRE/Foundations/Tsirelson/CodedPoly.lean` to one
measurement family and reuses its coded polynomial arithmetic.
-/

namespace NonmatricialTrace.Tracial.Tsirelson.Coded

open MIPRE MIPRE.Tsirelson MIPRE.Tsirelson.Coded

open MIPRE.ValueApprox
open HaltingGameValue (GameData)
open Primrec

/-- Identify both coded player tags with the same generator. -/
def syncLetter : Letter → Letter
  | Sum.inl t => Sum.inl t
  | Sum.inr t => Sum.inl t

/-- Canonicalise every letter of a word. -/
def syncWord (w : List Letter) : List Letter := w.map syncLetter

/-- Canonicalise every monomial of a coded polynomial before dominance is
computed. This is what makes word decoding injective on the checked residual. -/
def syncCPoly (p : CPoly) : CPoly := p.map fun m => (syncWord m.1, m.2)

/-- Validity of a letter, before canonicalisation. -/
abbrev ValidSyncLetter := ValidLetter

/-- Validity of a word, before canonicalisation. -/
abbrev ValidSyncWord := ValidWord

/-- Validity of a coded polynomial, before canonicalisation. -/
abbrev ValidSyncCPoly := ValidCPoly

/-- Validity of an optional letter, before canonicalisation. -/
abbrev ValidSyncOptLetter := ValidOptLetter

/-- Normalisation at `x`, or orthogonality of two distinct answers at `x`. -/
abbrev SyncRelIdx := ℕ ⊕ (ℕ × ℕ × ℕ)

/-- Validity of one relation index. -/
def ValidSyncRel (nX nA : ℕ) : SyncRelIdx → Prop
  | Sum.inl x => x ≤ nX
  | Sum.inr t => t.1 ≤ nX ∧ t.2.1 ≤ nA ∧ t.2.2 ≤ nA ∧ t.2.1 ≠ t.2.2

instance (nX nA : ℕ) : DecidablePred (ValidSyncRel nX nA)
  | Sum.inl x => inferInstanceAs (Decidable (x ≤ nX))
  | Sum.inr t => inferInstanceAs (Decidable
    (t.1 ≤ nX ∧ t.2.1 ≤ nA ∧ t.2.2 ≤ nA ∧ t.2.1 ≠ t.2.2))

/-- Orthogonality of two outcomes at one question. -/
def syncOrthPoly (t : ℕ × ℕ × ℕ) : CPoly :=
  [([Sum.inl (t.1, t.2.1), Sum.inl (t.1, t.2.2)], GInt.ofNat 1)]

/-- Normalisation or pairwise-orthogonality relation of the one PVM family. -/
def syncRelPoly (nA : ℕ) : SyncRelIdx → CPoly
  | Sum.inl x => aliceNorm nA x
  | Sum.inr t => syncOrthPoly t

/-- The commutator of two arbitrary coded polynomials. -/
def commutatorCPoly (uv : CPoly × CPoly) : CPoly :=
  cadd (cmul uv.1 uv.2) (cneg (cmul uv.2 uv.1))

/-- Ordinary ideal-monomial indices. -/
abbrev SyncIdeal := List (GInt × List Letter × SyncRelIdx × List Letter)
/-- Scalar-linear commutator terms. There are deliberately no surrounding
words. -/
abbrev SyncComm := List (GInt × List Letter × List Letter)

/-- A synchronous tracial certificate: scale, hermitian squares, ordinary ideal
monomials, and scalar-linear commutators. -/
abbrev TrCert := ℕ × List (Option Letter × CPoly) × SyncIdeal × SyncComm

/-- The normalisation-and-orthogonality ideal element. -/
def syncIdealSum (nA : ℕ) (ideal : SyncIdeal) : CPoly :=
  ideal.flatMap fun t => cscale t.1
    (cmul (cmul (cword t.2.1) (syncRelPoly nA t.2.2.1)) (cword t.2.2.2))

/-- The scalar-linear commutator element. -/
def syncCommSum (comm : SyncComm) : CPoly :=
  comm.flatMap fun t => cscale t.1 (commutatorCPoly (cword t.2.1, cword t.2.2))

/-- The residual of a synchronous tracial certificate. -/
def trCertR (d : GameData) (p q : ℕ) (cert : TrCert) : CPoly :=
  cscale (GInt.ofNat (cert.1 * cert.1 * p * W d)) (cconst (GInt.ofNat 1)) ++
    cneg (cscale (GInt.ofNat (cert.1 * cert.1 * q)) (Wint d)) ++
    cneg (sosSum cert.2.1) ++ cneg (syncIdealSum d.nA cert.2.2.1) ++
    cneg (syncCommSum cert.2.2.2)

/-- The canonicalised hermitian residual. -/
def trCertRh (d : GameData) (p q : ℕ) (cert : TrCert) : CPoly :=
  syncCPoly (trCertR d p q cert ++ cstar (trCertR d p q cert))

/-- All letters are valid for the alphabet. Letters of either tag are accepted, and
Bob tags are merged into Alice tags by canonicalisation in `trCertRh`. -/
def ValidTrCert (nX nA : ℕ) (cert : TrCert) : Prop :=
  (∀ t ∈ cert.2.1, ValidSyncOptLetter nX nA t.1 ∧ ValidSyncCPoly nX nA t.2) ∧
  (∀ t ∈ cert.2.2.1, ValidSyncWord nX nA t.2.1 ∧ ValidSyncRel nX nA t.2.2.1 ∧
    ValidSyncWord nX nA t.2.2.2) ∧
  (∀ t ∈ cert.2.2.2, ValidSyncWord nX nA t.2.1 ∧ ValidSyncWord nX nA t.2.2)

instance (nX nA : ℕ) : DecidablePred (ValidTrCert nX nA) := fun cert => by
  unfold ValidTrCert; infer_instance

/-- Exact finite upper-bound check for the tracial synchronous value. -/
def CheckTracialUpper (x : GameData × ℕ × ℕ) (cert : TrCert) : Prop :=
  0 < x.2.2 ∧ 1 ≤ cert.1 ∧ ValidTrCert x.1.nX x.1.nA cert ∧
    IsDominant (trCertRh x.1 x.2.1 x.2.2 cert)

instance (x : GameData × ℕ × ℕ) (cert : TrCert) : Decidable (CheckTracialUpper x cert) := by
  unfold CheckTracialUpper; infer_instance

section Validity

variable {nX nA : ℕ}

/-- Concatenation preserves validity. -/
theorem validSyncCPoly_append {p q : CPoly} :
    ValidSyncCPoly nX nA (p ++ q) ↔ ValidSyncCPoly nX nA p ∧ ValidSyncCPoly nX nA q :=
  validCPoly_append

/-- Negation preserves validity. -/
theorem validSyncCPoly_cneg {p : CPoly} :
    ValidSyncCPoly nX nA (cneg p) ↔ ValidSyncCPoly nX nA p :=
  validCPoly_cneg

/-- Scaling preserves validity. -/
theorem validSyncCPoly_cscale {c : GInt} {p : CPoly} :
    ValidSyncCPoly nX nA (cscale c p) ↔ ValidSyncCPoly nX nA p :=
  validCPoly_cscale

/-- The star preserves validity. -/
theorem validSyncCPoly_cstar {p : CPoly} :
    ValidSyncCPoly nX nA (cstar p) ↔ ValidSyncCPoly nX nA p :=
  validCPoly_cstar

/-- Products preserve validity. -/
theorem validSyncCPoly_cmul {p q : CPoly} (hp : ValidSyncCPoly nX nA p)
    (hq : ValidSyncCPoly nX nA q) : ValidSyncCPoly nX nA (cmul p q) :=
  validCPoly_cmul hp hq

/-- Constants are valid. -/
theorem validSyncCPoly_cconst (c : GInt) : ValidSyncCPoly nX nA (cconst c) :=
  validCPoly_cconst c

/-- A valid word is a valid polynomial. -/
theorem validSyncCPoly_cword {w : List Letter} (h : ValidSyncWord nX nA w) :
    ValidSyncCPoly nX nA (cword w) :=
  validCPoly_cword h

/-- A valid letter is a valid polynomial. -/
theorem validSyncCPoly_cletter {l : Letter} (h : ValidSyncLetter nX nA l) :
    ValidSyncCPoly nX nA (cletter l) :=
  validCPoly_cletter h

/-- Normalisation and orthogonality relations at valid indices are valid. -/
theorem validSyncCPoly_syncRelPoly {x : SyncRelIdx} (h : ValidSyncRel nX nA x) :
    ValidSyncCPoly nX nA (syncRelPoly nA x) := by
  rcases x with x | t
  · have hv : ValidRel nX nA (Sum.inl x) := h
    simpa only [syncRelPoly, relPoly] using (validCPoly_relPoly hv)
  · obtain ⟨hx, ha, hb, hab⟩ := h
    simp only [syncRelPoly, syncOrthPoly, ValidCPoly, ValidWord, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, ValidLetter]
    intro a ha
    rcases ha with rfl | rfl <;> simp [letterQ, letterA, hx, ha, hb]

/-- The integer game polynomial remains valid after identifying both players;
the coding itself is unchanged. -/
theorem validSyncCPoly_Wint (d : GameData) : ValidSyncCPoly d.nX d.nA (Wint d) :=
  validCPoly_Wint d

/-- An optional valid generator gives a valid polynomial. -/
theorem validSyncCPoly_optPoly {g : Option Letter} (h : ValidSyncOptLetter nX nA g) :
    ValidSyncCPoly nX nA (optPoly g) := by
  cases g with
  | none => exact validSyncCPoly_cconst _
  | some l => exact validSyncCPoly_cletter h

/-- Hermitian-square sums are valid. -/
theorem validSyncCPoly_sosSum {sos : List (Option Letter × CPoly)}
    (h : ∀ t ∈ sos, ValidSyncOptLetter nX nA t.1 ∧ ValidSyncCPoly nX nA t.2) :
    ValidSyncCPoly nX nA (sosSum sos) := by
  intro m hm
  simp only [sosSum, List.mem_flatMap] at hm
  obtain ⟨t, ht, hm⟩ := hm
  exact validSyncCPoly_cmul (validSyncCPoly_cmul (validSyncCPoly_cstar.mpr (h t ht).2)
    (validSyncCPoly_optPoly (h t ht).1)) (h t ht).2 m hm

/-- Ordinary ideal elements are valid. -/
theorem validSyncCPoly_syncIdealSum {ideal : SyncIdeal}
    (h : ∀ t ∈ ideal, ValidSyncWord nX nA t.2.1 ∧ ValidSyncRel nX nA t.2.2.1 ∧
      ValidSyncWord nX nA t.2.2.2) : ValidSyncCPoly nX nA (syncIdealSum nA ideal) := by
  intro m hm
  simp only [syncIdealSum, List.mem_flatMap] at hm
  obtain ⟨t, ht, hm⟩ := hm
  obtain ⟨h1, h2, h3⟩ := h t ht
  exact validSyncCPoly_cscale.mpr (validSyncCPoly_cmul (validSyncCPoly_cmul
    (validSyncCPoly_cword h1) (validSyncCPoly_syncRelPoly h2)) (validSyncCPoly_cword h3)) m hm

/-- Arbitrary scalar-linear commutators are valid. -/
theorem validSyncCPoly_syncCommSum {comm : SyncComm}
    (h : ∀ t ∈ comm, ValidSyncWord nX nA t.2.1 ∧ ValidSyncWord nX nA t.2.2) :
    ValidSyncCPoly nX nA (syncCommSum comm) := by
  intro m hm
  simp only [syncCommSum, List.mem_flatMap] at hm
  obtain ⟨t, ht, hm⟩ := hm
  have hu := validSyncCPoly_cword (h t ht).1
  have hv := validSyncCPoly_cword (h t ht).2
  exact validSyncCPoly_cscale.mpr (validSyncCPoly_append.mpr
    ⟨validSyncCPoly_cmul hu hv,
      validSyncCPoly_cneg.mpr (validSyncCPoly_cmul hv hu)⟩) m hm

/-- Canonicalisation preserves validity and uses only valid Alice-tagged
letters. -/
theorem validSyncCPoly_syncCPoly {p : CPoly} (h : ValidCPoly nX nA p) :
    ValidSyncCPoly nX nA (syncCPoly p) := by
  intro m hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  have hlValid := h q hq _ hl'
  rcases l' with p | p <;>
    simpa [syncLetter, ValidLetter, letterQ, letterA] using hlValid

/-- A valid tracial certificate has a valid residual. -/
theorem validSyncCPoly_trCertR {d : GameData} {cert : TrCert}
    (h : ValidTrCert d.nX d.nA cert) (p q : ℕ) : ValidSyncCPoly d.nX d.nA (trCertR d p q cert) := by
  refine validSyncCPoly_append.mpr ⟨validSyncCPoly_append.mpr ⟨validSyncCPoly_append.mpr
    ⟨validSyncCPoly_append.mpr ⟨validSyncCPoly_cscale.mpr (validSyncCPoly_cconst _),
      validSyncCPoly_cneg.mpr (validSyncCPoly_cscale.mpr (validSyncCPoly_Wint d))⟩,
      validSyncCPoly_cneg.mpr (validSyncCPoly_sosSum h.1)⟩,
      validSyncCPoly_cneg.mpr (validSyncCPoly_syncIdealSum h.2.1)⟩,
      validSyncCPoly_cneg.mpr (validSyncCPoly_syncCommSum h.2.2)⟩

/-- The hermitian residual is valid. -/
theorem validSyncCPoly_trCertRh {d : GameData} {cert : TrCert}
    (h : ValidTrCert d.nX d.nA cert) (p q : ℕ) : ValidSyncCPoly d.nX d.nA (trCertRh d p q cert) :=
  validSyncCPoly_syncCPoly <| validSyncCPoly_append.mpr
    ⟨validSyncCPoly_trCertR h p q,
      validSyncCPoly_cstar.mpr (validSyncCPoly_trCertR h p q)⟩

end Validity

/-! ## Primitive recursiveness -/

/-- Validity of words is primitive recursive. -/
theorem primrecRel_validSyncWord :
    PrimrecRel fun (w : List Letter) (n : ℕ × ℕ) => ValidSyncWord n.1 n.2 w :=
  primrecRel_validWord

/-- Validity of coded polynomials is primitive recursive. -/
theorem primrecRel_validSyncCPoly :
    PrimrecRel fun (p : CPoly) (n : ℕ × ℕ) => ValidSyncCPoly n.1 n.2 p :=
  primrecRel_validCPoly

/-- Validity of optional generators is primitive recursive. -/
theorem primrecRel_validSyncOptLetter :
    PrimrecRel fun (g : Option Letter) (n : ℕ × ℕ) => ValidSyncOptLetter n.1 n.2 g :=
  primrecRel_validOptLetter

/-- Validity of normalisation and orthogonality indices is primitive recursive. -/
theorem primrecRel_validSyncRel :
    PrimrecRel fun (x : SyncRelIdx) (n : ℕ × ℕ) => ValidSyncRel n.1 n.2 x := by
  have hN : Primrec₂ fun (x : SyncRelIdx × (ℕ × ℕ)) (q : ℕ) => decide (q ≤ x.2.1) :=
    (nat_le.decide.comp snd (fst.comp (snd.comp fst))).to₂
  have hO : Primrec₂ fun (x : SyncRelIdx × (ℕ × ℕ)) (t : ℕ × ℕ × ℕ) => decide
        (t.1 ≤ x.2.1 ∧ t.2.1 ≤ x.2.2 ∧ t.2.2 ≤ x.2.2 ∧ t.2.1 ≠ t.2.2) := by
    have hnX : Primrec fun x : (SyncRelIdx × (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        x.1.2.1 := fst.comp (snd.comp fst)
    have hnA : Primrec fun x : (SyncRelIdx × (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        x.1.2.2 := snd.comp (snd.comp fst)
    have hx := nat_le.comp (fst.comp snd) hnX
    have ha := nat_le.comp (fst.comp (snd.comp snd)) hnA
    have hb := nat_le.comp (snd.comp (snd.comp snd)) hnA
    have hne : PrimrecPred fun x : (SyncRelIdx × (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        x.2.2.1 ≠ x.2.2.2 := PrimrecPred.not
      (Primrec.eq.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
    exact (PrimrecPred.and hx (PrimrecPred.and ha (PrimrecPred.and hb hne))).decide.to₂
  refine ⟨inferInstance, (sumCasesOn fst hN hO).of_eq fun x => ?_⟩
  rcases x with ⟨x | t, n⟩ <;> rfl

/-- Expansion of arbitrary commutators is primitive recursive. -/
theorem primrec_commutatorCPoly : Primrec commutatorCPoly := by
  have huv : Primrec fun uv : CPoly × CPoly => cmul uv.1 uv.2 := primrec_cmul.comp fst snd
  have hvu : Primrec fun uv : CPoly × CPoly => cmul uv.2 uv.1 := primrec_cmul.comp snd fst
  exact (list_append.comp huv (primrec_cneg.comp hvu)).of_eq fun _ => rfl

/-- The coded orthogonality polynomial is primitive recursive. -/
theorem primrec_syncOrthPoly : Primrec syncOrthPoly := by
  have ha : Primrec fun t : ℕ × ℕ × ℕ => (Sum.inl (t.1, t.2.1) : Letter) :=
    sumInl.comp (fst.pair (fst.comp snd))
  have hb : Primrec fun t : ℕ × ℕ × ℕ => (Sum.inl (t.1, t.2.2) : Letter) :=
    sumInl.comp (fst.pair (snd.comp snd))
  have hw := list_cons.comp ha (list_cons.comp hb (const []))
  exact list_cons.comp (hw.pair (const (GInt.ofNat 1))) (const [])

/-- Normalisation and orthogonality relations are primitive recursive. -/
theorem primrec_syncRelPoly : Primrec₂ syncRelPoly := by
  have hOld : Primrec₂ fun (x : ℕ × SyncRelIdx) (q : ℕ) => aliceNorm x.1 q :=
    (primrec_aliceNorm.comp (fst.comp fst) snd).to₂
  have hNew : Primrec₂ fun (_ : ℕ × SyncRelIdx) (t : ℕ × ℕ × ℕ) => syncOrthPoly t :=
    (primrec_syncOrthPoly.comp snd).to₂
  exact (sumCasesOn snd hOld hNew).of_eq fun x => by
    rcases x with ⟨nA, q | t⟩ <;> rfl

/-- Canonicalising a letter is primitive recursive. -/
theorem primrec_syncLetter : Primrec syncLetter := by
  have hb : Primrec₂ fun (_ : Letter) (p : ℕ × ℕ) => (Sum.inl p : Letter) :=
    (sumInl.comp snd).to₂
  exact (sumCasesOn (f := fun l : Letter => l)
    (g := fun (_ : Letter) (p : ℕ × ℕ) => (Sum.inl p : Letter))
    (h := fun (_ : Letter) (p : ℕ × ℕ) => (Sum.inl p : Letter)) Primrec.id hb hb).of_eq
    fun l => by cases l <;> rfl

/-- Canonicalising a word is primitive recursive. -/
theorem primrec_syncWord : Primrec syncWord :=
  list_map Primrec.id (primrec_syncLetter.comp snd)

/-- Canonicalising a coded polynomial is primitive recursive. -/
theorem primrec_syncCPoly : Primrec syncCPoly :=
  list_map Primrec.id ((primrec_syncWord.comp (fst.comp snd)).pair (snd.comp snd))

/-- The ordinary ideal sum is primitive recursive. -/
theorem primrec_syncIdealSum : Primrec₂ syncIdealSum := by
  have ht : Primrec fun y : (ℕ × SyncIdeal) × (GInt × List Letter × SyncRelIdx × List Letter) =>
    y.2 := snd
  have hw := primrec_cword.comp (fst.comp (snd.comp ht))
  have hρ := primrec_syncRelPoly.comp (fst.comp fst) (fst.comp (snd.comp (snd.comp ht)))
  have hw' := primrec_cword.comp (snd.comp (snd.comp (snd.comp ht)))
  exact list_flatMap snd
    (primrec_cscale.comp (fst.comp ht) (primrec_cmul.comp (primrec_cmul.comp hw hρ) hw')).to₂

/-- The scalar-linear commutator sum is primitive recursive. -/
theorem primrec_syncCommSum : Primrec syncCommSum := by
  have ht : Primrec fun y : SyncComm × (GInt × List Letter × List Letter) => y.2 := snd
  have hp : Primrec fun y : SyncComm × (GInt × List Letter × List Letter) =>
      (cword y.2.2.1, cword y.2.2.2) :=
    (primrec_cword.comp (fst.comp (snd.comp ht))).pair
      (primrec_cword.comp (snd.comp (snd.comp ht)))
  exact list_flatMap Primrec.id
    (primrec_cscale.comp (fst.comp ht) (primrec_commutatorCPoly.comp hp)).to₂

/-- The tracial residual is primitive recursive. -/
theorem primrec_trCertR :
    Primrec fun x : (GameData × ℕ × ℕ) × TrCert => trCertR x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  have hd : Primrec fun x : (GameData × ℕ × ℕ) × TrCert => x.1.1 := fst.comp fst
  have hp : Primrec fun x : (GameData × ℕ × ℕ) × TrCert => x.1.2.1 := fst.comp (snd.comp fst)
  have hq : Primrec fun x : (GameData × ℕ × ℕ) × TrCert => x.1.2.2 := snd.comp (snd.comp fst)
  have hN : Primrec fun x : (GameData × ℕ × ℕ) × TrCert => x.2.1 := fst.comp snd
  have hNN := nat_mul.comp hN hN
  have h1 := primrec_cscale.comp
    (GInt.primrec_ofNat.comp (nat_mul.comp (nat_mul.comp hNN hp) (primrec_W.comp hd)))
    (const (cconst (GInt.ofNat 1)))
  have h2 := primrec_cneg.comp (primrec_cscale.comp
    (GInt.primrec_ofNat.comp (nat_mul.comp hNN hq)) (primrec_Wint.comp hd))
  have hsos : Primrec fun x : (GameData × ℕ × ℕ) × TrCert => x.2.2.1 := fst.comp (snd.comp snd)
  have hideal : Primrec fun x : (GameData × ℕ × ℕ) × TrCert => x.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp snd))
  have hcomm : Primrec fun x : (GameData × ℕ × ℕ) × TrCert => x.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp snd))
  have h3 := primrec_cneg.comp (primrec_sosSum.comp hsos)
  have h4 := primrec_cneg.comp (primrec_syncIdealSum.comp (GameData.primrec_nA.comp hd) hideal)
  have h5 := primrec_cneg.comp (primrec_syncCommSum.comp hcomm)
  exact (list_append.comp (list_append.comp (list_append.comp (list_append.comp h1 h2) h3) h4)
    h5).of_eq fun _ => rfl

/-- The hermitian residual is primitive recursive. -/
theorem primrec_trCertRh :
    Primrec fun x : (GameData × ℕ × ℕ) × TrCert => trCertRh x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  primrec_syncCPoly.comp (list_append.comp primrec_trCertR (primrec_cstar.comp primrec_trCertR))

/-- Certificate validity is primitive recursive. -/
theorem primrecRel_validTrCert :
    PrimrecRel fun (cert : TrCert) (n : ℕ × ℕ) => ValidTrCert n.1 n.2 cert := by
  have hsos := PrimrecRel.forall_mem_list
    (R := fun (t : Option Letter × CPoly) (n : ℕ × ℕ) =>
      ValidSyncOptLetter n.1 n.2 t.1 ∧ ValidSyncCPoly n.1 n.2 t.2)
    (PrimrecPred.and (primrecRel_validSyncOptLetter.comp (fst.comp fst) snd)
      (primrecRel_validSyncCPoly.comp (snd.comp fst) snd))
  have hideal := PrimrecRel.forall_mem_list
    (R := fun (t : GInt × List Letter × SyncRelIdx × List Letter) (n : ℕ × ℕ) =>
      ValidSyncWord n.1 n.2 t.2.1 ∧ ValidSyncRel n.1 n.2 t.2.2.1 ∧
        ValidSyncWord n.1 n.2 t.2.2.2)
    (PrimrecPred.and (primrecRel_validSyncWord.comp (fst.comp (snd.comp fst)) snd)
      (PrimrecPred.and (primrecRel_validSyncRel.comp (fst.comp (snd.comp (snd.comp fst))) snd)
        (primrecRel_validSyncWord.comp (snd.comp (snd.comp (snd.comp fst))) snd)))
  have hcomm := PrimrecRel.forall_mem_list
    (R := fun (t : GInt × List Letter × List Letter) (n : ℕ × ℕ) =>
      ValidSyncWord n.1 n.2 t.2.1 ∧ ValidSyncWord n.1 n.2 t.2.2)
    (PrimrecPred.and (primrecRel_validSyncWord.comp (fst.comp (snd.comp fst)) snd)
      (primrecRel_validSyncWord.comp (snd.comp (snd.comp fst)) snd))
  exact (PrimrecPred.and (hsos.comp (fst.comp (snd.comp fst)) snd)
    (PrimrecPred.and (hideal.comp (fst.comp (snd.comp (snd.comp fst))) snd)
      (hcomm.comp (snd.comp (snd.comp (snd.comp fst))) snd))).of_eq fun _ => Iff.rfl

/-- **The synchronous tracial upper-bound check is primitive recursive.** -/
theorem primrecRel_checkTracialUpper : PrimrecRel CheckTracialUpper := by
  have hn : Primrec fun x : (GameData × ℕ × ℕ) × TrCert => (x.1.1.nX, x.1.1.nA) :=
    (GameData.primrec_nX.comp (fst.comp fst)).pair (GameData.primrec_nA.comp (fst.comp fst))
  exact (PrimrecPred.and (nat_lt.comp (const 0) (snd.comp (snd.comp fst)))
    (PrimrecPred.and (nat_le.comp (const 1) (fst.comp snd))
      (PrimrecPred.and (primrecRel_validTrCert.comp snd hn)
        (primrecPred_isDominant.comp primrec_trCertRh)))).of_eq fun _ => Iff.rfl

end NonmatricialTrace.Tracial.Tsirelson.Coded

end
