/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

/-!
# Kernel-Checked Certificate for the First 420 Primes and BBMST22 Recurrence (`δ = 1/4`)

All chunks have length ≤ 200 so every check reduces purely in the Lean 4 kernel (`decide`,
zero `native_decide`, zero axioms) under default `maxRecDepth`.
-/

@[expose] public section

namespace JSP000475

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def fScale : ℕ := 1000000

def isPrimeCert (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => p * p > n || n % p != 0)

def checkWitnesses (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
      (if d == 0 then isPrimeCert n else (2 ≤ d && d < n && n % d == 0)) &&
      checkWitnesses (n + 1) ds

lemma checkWitnesses_append : ∀ (n : ℕ) (a b : List ℕ),
    checkWitnesses n (a ++ b) = (checkWitnesses n a && checkWitnesses (n + a.length) b)
  | _, [], _ => by simp [checkWitnesses]
  | n, d :: a, b => by
    simp only [List.cons_append, checkWitnesses, List.length_cons, Bool.and_assoc]
    rw [checkWitnesses_append (n + 1) a b, show n + 1 + a.length = n + (a.length + 1) by omega]

def checkFStep (p fPrev fNext : ℕ) : Bool :=
  let pm1 := p - 1
  let den := 3 * fScale * pm1 * pm1
  let num4 := 4 * fPrev
  decide (num4 < den) &&
  decide (fPrev * (3 * pm1 * pm1 + 4 * (3 * p - 1)) * fScale ≤ fNext * (den - num4))

def checkFCertAux (n : ℕ) : List ℕ → List ℕ → Bool
  | _, [] => true
  | _, [_] => true
  | [], _ :: _ :: _ => false
  | d :: ds, fPrev :: fNext :: fs =>
      if d == 0 then
        checkFStep n fPrev fNext && checkFCertAux (n + 1) ds (fNext :: fs)
      else
        checkFCertAux (n + 1) ds (fPrev :: fNext :: fs)

def checkFCertRun (n : ℕ) : List ℕ → List ℕ → Option (ℕ × List ℕ)
  | [], fs => some (n, fs)
  | _, [] => none
  | _, [fLast] => some (n, [fLast])
  | d :: ds, fPrev :: fNext :: fs =>
      if d == 0 then
        if checkFStep n fPrev fNext then checkFCertRun (n + 1) ds (fNext :: fs) else none
      else
        checkFCertRun (n + 1) ds (fPrev :: fNext :: fs)

lemma checkFCertRun_append_aux : ∀ (n : ℕ) (a b fs : List ℕ) (n1 : ℕ) (fs1 : List ℕ),
    checkFCertRun n a fs = some (n1, fs1) →
    checkFCertAux n1 b fs1 = true →
    checkFCertAux n (a ++ b) fs = true
  | _, [], _, _, _, _, h, hb => by
    simp only [checkFCertRun, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simpa using hb
  | _, _ :: _, _, [], _, _, h, _ => by simp [checkFCertRun] at h
  | _, _ :: _, _, [_], _, _, _, _ => by simp [checkFCertAux]
  | n, d :: a, b, fPrev :: fNext :: fs, n1, fs1, h, hb => by
    simp only [List.cons_append, checkFCertAux]
    simp only [checkFCertRun] at h
    by_cases hd0 : (d == 0) = true
    · simp only [hd0] at h ⊢
      by_cases hs : checkFStep n fPrev fNext = true
      · simp only [hs, ↓reduceIte] at h
        simp only [hs, Bool.true_and]
        exact checkFCertRun_append_aux (n + 1) a b (fNext :: fs) n1 fs1 h hb
      · simp [hs] at h
    · simp only [hd0] at h ⊢
      exact checkFCertRun_append_aux (n + 1) a b (fPrev :: fNext :: fs) n1 fs1 h hb

def wChunk0 : List ℕ := [
  0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2,
  3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3,
  2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2,
  7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0,
  2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2,
  0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0,
  2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2,
  3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3
]
def wChunk1 : List ℕ := [
  2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2,
  0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0,
  2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2,
  0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7,
  2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 17, 2, 5, 2,
  3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3,
  2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2,
  13, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0
]
def wChunk2 : List ℕ := [
  2, 13, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2,
  7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11,
  2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2, 5, 2,
  3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3,
  2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2,
  17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19,
  2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2,
  0, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0
]
def wChunk3 : List ℕ := [
  2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2,
  3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3,
  2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 0, 2, 3, 2,
  0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0,
  2, 19, 2, 3, 2, 7, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2,
  0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0,
  2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 5, 2,
  3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 13, 2, 3, 2, 0, 2, 17, 2, 3
]
def wChunk4 : List ℕ := [
  2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 0, 2, 0, 2, 3, 2,
  0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23,
  2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2,
  0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17,
  2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 5, 2,
  3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 13, 2, 3,
  2, 0, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2,
  0, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 23, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7
]
def wChunk5 : List ℕ := [
  2, 17, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2,
  13, 2, 3, 2, 0, 2, 0, 2, 3, 2, 17, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0,
  2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 29, 2, 5, 2,
  3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3,
  2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 0, 2, 3, 2,
  7, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 0,
  2, 0, 2, 3, 2, 13, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2,
  11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 29, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 0
]
def wChunk6 : List ℕ := [
  2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 5, 2,
  3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 11, 2, 3, 2, 29, 2, 0, 2, 3,
  2, 7, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 19, 2, 3, 2,
  0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0,
  2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2,
  0, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7,
  2, 3, 2, 5, 2, 23, 2, 3, 2, 0, 2, 29, 2, 3, 2, 0, 2, 37, 2, 3, 2, 0, 2, 5, 2,
  3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 0, 2, 3
]
def wChunk7 : List ℕ := [
  2, 23, 2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 0, 2, 3, 2,
  0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0,
  2, 0, 2, 3, 2, 31, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2,
  7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19,
  2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2, 0, 2, 5, 2,
  3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3,
  2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2,
  19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0
]
def wChunk8 : List ℕ := [
  2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2,
  0, 2, 3, 2, 7, 2, 23, 2, 3, 2, 0, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13,
  2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2,
  3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3,
  2, 13, 2, 5, 2, 3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 0, 2, 3, 2,
  11, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 37, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17,
  2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2,
  0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 0
]
def wChunk9 : List ℕ := [
  2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 7, 2, 3, 2, 23, 2, 17, 2, 3, 2, 0, 2, 5, 2,
  3, 2, 31, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 0, 2, 43, 2, 3,
  2, 17, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2,
  0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0,
  2, 11, 2, 3, 2, 0, 2, 23, 2, 3, 2, 0, 2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2,
  41, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 0, 2, 0,
  2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 5, 2,
  3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3
]
def wChunk10 : List ℕ := [
  2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 43, 2, 7, 2, 3, 2,
  0, 2, 0, 2, 3, 2, 19, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7,
  2, 0, 2, 3, 2, 11, 2, 29, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2,
  31, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 11,
  2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 29, 2, 13, 2, 3, 2, 11, 2, 5, 2,
  3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 7, 2, 3,
  2, 0, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, 41, 2, 3, 2,
  7, 2, 0, 2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 31
]
def wChunk11 : List ℕ := [
  2, 0, 2, 3, 2, 0, 2, 47, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2,
  17, 2, 3, 2, 23, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 0,
  2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 31, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2,
  3, 2, 43, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 29, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3,
  2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 23, 2, 3, 2,
  13, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0,
  2, 13, 2, 3, 2, 0, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2, 0, 2, 3, 2, 5, 2,
  0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7
]
def wChunk12 : List ℕ := [
  2, 3, 2, 5, 2, 29, 2, 3, 2, 0, 2, 19, 2, 3, 2, 0, 2, 41, 2, 3, 2, 0, 2, 5, 2,
  3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 31, 2, 3,
  2, 11, 2, 5, 2, 3, 2, 0, 2, 23, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2,
  0, 2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41,
  2, 0, 2, 3, 2, 23, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2,
  7, 2, 3, 2, 0, 2, 17, 2, 3, 2, 43, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0,
  2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 31, 2, 5, 2,
  3, 2, 0, 2, 29, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 23, 2, 3
]
def wChunk13 : List ℕ := [
  2, 19, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 43, 2, 3, 2,
  37, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11,
  2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2,
  0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 37,
  2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2,
  3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 13, 2, 3, 2, 41, 2, 0, 2, 3,
  2, 0, 2, 5, 2, 3, 2, 31, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 17, 2, 47, 2, 3, 2,
  0, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0
]
def wChunk14 : List ℕ := [
  2, 0, 2, 3, 2, 7, 2, 53, 2, 3, 2, 29, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2,
  11, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0,
  2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 47, 2, 19, 2, 3, 2, 13, 2, 5, 2,
  3, 2, 0, 2, 43, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 13, 2, 3,
  2, 0
]

section CertChecks
set_option maxRecDepth 4096

lemma wChunk0_len : wChunk0.length = 200 := by decide
lemma wChunk0_ok : checkWitnesses 2 wChunk0 = true := by decide
lemma wChunk1_len : wChunk1.length = 200 := by decide
lemma wChunk1_ok : checkWitnesses 202 wChunk1 = true := by decide
lemma wChunk2_len : wChunk2.length = 200 := by decide
lemma wChunk2_ok : checkWitnesses 402 wChunk2 = true := by decide
lemma wChunk3_len : wChunk3.length = 200 := by decide
lemma wChunk3_ok : checkWitnesses 602 wChunk3 = true := by decide
lemma wChunk4_len : wChunk4.length = 200 := by decide
lemma wChunk4_ok : checkWitnesses 802 wChunk4 = true := by decide
lemma wChunk5_len : wChunk5.length = 200 := by decide
lemma wChunk5_ok : checkWitnesses 1002 wChunk5 = true := by decide
lemma wChunk6_len : wChunk6.length = 200 := by decide
lemma wChunk6_ok : checkWitnesses 1202 wChunk6 = true := by decide
lemma wChunk7_len : wChunk7.length = 200 := by decide
lemma wChunk7_ok : checkWitnesses 1402 wChunk7 = true := by decide
lemma wChunk8_len : wChunk8.length = 200 := by decide
lemma wChunk8_ok : checkWitnesses 1602 wChunk8 = true := by decide
lemma wChunk9_len : wChunk9.length = 200 := by decide
lemma wChunk9_ok : checkWitnesses 1802 wChunk9 = true := by decide
lemma wChunk10_len : wChunk10.length = 200 := by decide
lemma wChunk10_ok : checkWitnesses 2002 wChunk10 = true := by decide
lemma wChunk11_len : wChunk11.length = 200 := by decide
lemma wChunk11_ok : checkWitnesses 2202 wChunk11 = true := by decide
lemma wChunk12_len : wChunk12.length = 200 := by decide
lemma wChunk12_ok : checkWitnesses 2402 wChunk12 = true := by decide
lemma wChunk13_len : wChunk13.length = 200 := by decide
lemma wChunk13_ok : checkWitnesses 2602 wChunk13 = true := by decide
lemma wChunk14_len : wChunk14.length = 102 := by decide
lemma wChunk14_ok : checkWitnesses 2802 wChunk14 = true := by decide

def primeWitness : List ℕ := wChunk0 ++ wChunk1 ++ wChunk2 ++ wChunk3 ++ wChunk4 ++ wChunk5 ++ wChunk6 ++ wChunk7 ++ wChunk8 ++ wChunk9 ++ wChunk10 ++ wChunk11 ++ wChunk12 ++ wChunk13 ++ wChunk14

lemma primeWitness_length : primeWitness.length = 2902 := by
  simp only [primeWitness, List.length_append, wChunk0_len, wChunk1_len, wChunk2_len, wChunk3_len, wChunk4_len, wChunk5_len, wChunk6_len, wChunk7_len, wChunk8_len, wChunk9_len, wChunk10_len, wChunk11_len, wChunk12_len, wChunk13_len, wChunk14_len]

lemma checkWitnesses_ok : checkWitnesses 2 primeWitness = true := by
  unfold primeWitness
  repeat rw [checkWitnesses_append]
  simp only [List.length_append, wChunk0_len, wChunk1_len, wChunk2_len, wChunk3_len, wChunk4_len, wChunk5_len, wChunk6_len, wChunk7_len, wChunk8_len, wChunk9_len, wChunk10_len, wChunk11_len, wChunk12_len, wChunk13_len,
    Nat.reduceAdd,
    wChunk0_ok, wChunk1_ok, wChunk2_ok, wChunk3_ok, wChunk4_ok, wChunk5_ok, wChunk6_ok, wChunk7_ok, wChunk8_ok, wChunk9_ok, wChunk10_ok, wChunk11_ok, wChunk12_ok, wChunk13_ok, wChunk14_ok, Bool.true_and]

set_option maxRecDepth 2000 in
def fC0 : List ℕ := [
  2550000, 4901841, 7482322, 10867930, 14520008, 19001587, 23807331, 28440890, 33738853, 38907547, 44299468, 50268634, 56492588, 62638770, 68714317,
  75261559, 81752259, 88435604, 95567953, 102660903, 109947684, 117201843, 124225570, 131404222, 138930632, 146623561, 154680150, 162915880, 170447300, 178113918,
  185763411, 193693024, 201325261, 209213797, 217089571, 224952938, 232930627, 240897568, 248854031, 257036894, 264982803, 273140266, 281401226, 289879531, 298030607,
  305882972, 313818655, 321931607, 330130870, 338323909, 346693459, 354880085, 363060846, 371235839, 379405159, 387730425, 396051109, 404446629, 412997612, 421389505,
  429486956, 437648541, 445944637, 454306585, 462396477, 470481434, 478438008, 486510533, 494639142, 502763297, 510824286, 518880694, 526932574, 535035847, 543134906,
  551175696, 559265419, 567298627, 575226194, 583249140, 591169508, 599182457, 607191343, 615244148, 623293123, 631291683, 639332328, 647461463, 655633429, 663666737,
  671652800, 679678238, 687657597, 695675322, 703689562, 711578584, 719543662, 727272993, 734998273, 742646649, 750290881, 757931003, 765637491, 773340082, 780969889,
  788595719, 796217602, 803902289, 811583220, 819260424, 826966660, 834734866, 842402629, 850004008, 857663825, 865351200, 873035092, 880715524, 888453673, 896097998,
  903768552, 911435741, 919070464, 926644717, 934187534, 941671975, 949125955, 956576388, 964023296, 971492935, 978933122, 986369850, 993828712, 1001258836, 1008710711,
  1016060426, 1023358598, 1030582816, 1037849936, 1045067485, 1052327249, 1059606463, 1066928115, 1074200965, 1081381763, 1088580942, 1095820405, 1103078404, 1110247052, 1117433519
]
def fC1 : List ℕ := [
  1124659068, 1131902583, 1138997804, 1146109922, 1153198635, 1160244445, 1167267424, 1174306444, 1181342171, 1188374621, 1195328492, 1202297617, 1209263468, 1216226061, 1223167219,
  1230105138, 1236986492, 1243882177, 1250774643, 1257698865, 1264585185, 1271502849, 1278417380, 1285294704, 1292202774, 1299074089, 1305975762, 1312874373, 1319671676, 1326481975,
  1333321410, 1340173922, 1347023418, 1353869911, 1360697581, 1367522265, 1374343976, 1381040647, 1387764258, 1394455095, 1401128226, 1407769289, 1414407365, 1421042467, 1427660394,
  1434233304, 1440817139, 1447398029, 1453975987, 1460578517, 1467178151, 1473734180, 1480260578, 1486705508, 1493173387, 1499651314, 1506126370, 1512624317, 1519119426, 1525624523,
  1532152454, 1538690423, 1545187465, 1551706987, 1558223750, 1564566465, 1570906386, 1577243524, 1583566154, 1589816806, 1596042043, 1602219906, 1608406044, 1614611520, 1620825306,
  1627036364, 1633233756, 1639439335, 1645664018, 1651886017, 1658072988, 1664235994, 1670417530, 1676607015, 1682815071, 1689031109, 1695244530, 1701423896, 1707569650, 1713702577,
  1719802564, 1725899960, 1732004770, 1738107008, 1744196773, 1750293850, 1756378556, 1762470506, 1768521139, 1774578858, 1780634060, 1786705903, 1792784827, 1798861263, 1804954301,
  1811044870, 1817114052, 1823115683, 1829114859, 1835120729, 1841142451, 1847080589, 1853025176, 1858985103, 1864924927, 1870836101, 1876762277, 1882668727, 1888564194, 1894457283,
  1900348000, 1906236353, 1912072046, 1917905387, 1923744646, 1929598098, 1935424551, 1941232406, 1947013786, 1952784875, 1958514220, 1964210201, 1969903891, 1975602977, 1981315148,
  1987032731, 1992763419, 1998476535, 2004164657, 2009850534, 2015534173, 2021171090, 2026820486, 2032431171, 2038054136, 2043617558, 2049178783, 2054730778, 2060280589, 2065835213
]
def fC2 : List ℕ := [
  2071401648, 2076972909, 2082535039, 2088095013, 2093639043, 2099194678, 2104734474, 2110245021, 2115740026, 2121232914, 2126703813, 2132185800, 2137672284, 2143169870, 2148652213,
  2154112919, 2159584526, 2165021832, 2170469880, 2175915868, 2181366185, 2186827220, 2192273482, 2197711383, 2203109731, 2208450872, 2213796059, 2219139237, 2224474390, 2229777728,
  2235090928, 2240408068, 2245717318, 2250995330, 2256283007, 2261574536, 2266858306, 2272140122, 2277419988, 2282703656, 2287968232, 2293242262, 2298469228, 2303694274, 2308928552,
  2314160918, 2319396934, 2324631046, 2329841227, 2335049517, 2340261379, 2345482277, 2350701294, 2355923879, 2361144592, 2366347231, 2371548009, 2376746930, 2381922725, 2387101963,
  2392279359, 2397439176, 2402591951, 2407742900, 2412897210, 2417998467, 2423067729, 2428125235, 2433175999, 2438229915, 2443282049, 2448342254, 2453400683, 2458418374, 2463419879,
  2468429210, 2473412966, 2478390252, 2483370511, 2488334958, 2493279075, 2498212245, 2503152898, 2508096436, 2513033673, 2517969202, 2522903027, 2527839704, 2532783788, 2537730728,
  2542675975, 2547615004, 2552556865, 2557506078, 2562453611, 2567390479, 2572334640, 2577268189, 2582195625, 2587125838, 2592036738, 2596937227, 2601823021, 2606715846, 2611607033,
  2616500910, 2621401805, 2626279555, 2631138643, 2636000354, 2640860451, 2645714721, 2650567385, 2655422643, 2660251287, 2665074205, 2669887306, 2674698824
]

def fCert : List ℕ := fC0 ++ fC1 ++ fC2

lemma fC0_len : fC0.length = 150 := by decide
lemma fC1_len : fC1.length = 150 := by decide
lemma fC2_len : fC2.length = 118 := by decide

lemma fCert_length : fCert.length = 418 := by
  simp only [fCert, List.length_append, fC0_len, fC1_len, fC2_len]

lemma fCert_head : fCert.head? = some 2550000 := by
  simp only [fCert]; decide

lemma fCert_last_le : fCert.getLastD 0 ≤ 2800000000 := by
  have h : fCert.getLastD 0 = fC2.getLastD 0 := by
    simp only [fCert, List.getLastD_eq_getLast?,
      List.getLast?_append_of_ne_nil _ (by decide : fC2 ≠ [])]
  rw [h]; decide

lemma fRun0 : checkFCertRun 7 (wChunk0.drop 5) (fCert.drop 0) = some (202, fCert.drop 43) := by decide
lemma fRun1 : checkFCertRun 202 (wChunk1) (fCert.drop 43) = some (402, fCert.drop 76) := by decide
lemma fRun2 : checkFCertRun 402 (wChunk2) (fCert.drop 76) = some (602, fCert.drop 107) := by decide
lemma fRun3 : checkFCertRun 602 (wChunk3) (fCert.drop 107) = some (802, fCert.drop 136) := by decide
lemma fRun4 : checkFCertRun 802 (wChunk4) (fCert.drop 136) = some (1002, fCert.drop 165) := by decide
lemma fRun5 : checkFCertRun 1002 (wChunk5) (fCert.drop 165) = some (1202, fCert.drop 194) := by decide
lemma fRun6 : checkFCertRun 1202 (wChunk6) (fCert.drop 194) = some (1402, fCert.drop 219) := by decide
lemma fRun7 : checkFCertRun 1402 (wChunk7) (fCert.drop 219) = some (1602, fCert.drop 249) := by decide
lemma fRun8 : checkFCertRun 1602 (wChunk8) (fCert.drop 249) = some (1802, fCert.drop 276) := by decide
lemma fRun9 : checkFCertRun 1802 (wChunk9) (fCert.drop 276) = some (2002, fCert.drop 300) := by decide
lemma fRun10 : checkFCertRun 2002 (wChunk10) (fCert.drop 300) = some (2202, fCert.drop 324) := by decide
lemma fRun11 : checkFCertRun 2202 (wChunk11) (fCert.drop 324) = some (2402, fCert.drop 354) := by decide
lemma fRun12 : checkFCertRun 2402 (wChunk12) (fCert.drop 354) = some (2602, fCert.drop 375) := by decide
lemma fRun13 : checkFCertRun 2602 (wChunk13) (fCert.drop 375) = some (2802, fCert.drop 405) := by decide
lemma fRun14 : checkFCertAux 2802 (wChunk14) (fCert.drop 405) = true := by decide

lemma primeWitness_drop5 : primeWitness.drop 5 =
    wChunk0.drop 5 ++ (wChunk1 ++ (wChunk2 ++ (wChunk3 ++ (wChunk4 ++ (wChunk5 ++ (wChunk6 ++ (wChunk7 ++ (wChunk8 ++ (wChunk9 ++ (wChunk10 ++ (wChunk11 ++ (wChunk12 ++ (wChunk13 ++ wChunk14))))))))))))) := by
  unfold primeWitness
  simp only [List.append_assoc]
  rw [List.drop_append_of_le_length (by rw [wChunk0_len]; omega)]

lemma checkFCert_ok : checkFCertAux 7 (primeWitness.drop 5) fCert = true := by
  rw [primeWitness_drop5]
  have h0 : fCert = fCert.drop 0 := by simp
  rw [h0]
  exact checkFCertRun_append_aux _ _ _ _ _ _ fRun0 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun1 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun2 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun3 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun4 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun5 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun6 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun7 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun8 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun9 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun10 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun11 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun12 <|
    checkFCertRun_append_aux _ _ _ _ _ _ fRun13 fRun14

def checkLcmAux (n l p5 p16 : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      let l' := Nat.lcm l n
      let p5' := p5 * 5
      let p16' := p16 * 16
      decide (p5' * l' ≤ p16') && checkLcmAux (n + 1) l' p5' p16' k

lemma checkLcmAux_250 : checkLcmAux 1 1 1 1 250 = true := by decide

end CertChecks

end JSP000475
