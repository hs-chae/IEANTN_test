/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import GoldbachDirect.Correspondence.Specification
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace RHFrontier.FiniteAnchorPV
open GoldbachDirect
def anchor_is_prime_ast : Function :=
  {result := .u64, name := "anchor_is_prime", parameters := [(.u64, "n")], emptyVoid := false, body := (.block [(.ite (.binary .lt (.variable "n") (.literal (.integer 2 "ULL"))) (.block [(.returnValue (some (.literal (.integer 0 "ULL"))))]) none), (.declare .u64 "d" (some (.literal (.integer 2 "ULL")))), (.whileLoop (.binary .le (.variable "d") (.paren (.binary .div (.variable "n") (.variable "d")))) (.block [(.ite (.binary .eq (.paren (.binary .mod (.variable "n") (.variable "d"))) (.literal (.integer 0 "ULL"))) (.block [(.returnValue (some (.literal (.integer 0 "ULL"))))]) none), (.assign (.variable "d") (.paren (.binary .add (.variable "d") (.literal (.integer 1 "ULL")))))])), (.returnValue (some (.literal (.integer 1 "ULL"))))])}

def anchor_prime_count_ast : Function :=
  {result := .u64, name := "anchor_prime_count", parameters := [], emptyVoid := true, body := (.block [(.declare .u64 "n" (some (.literal (.integer 2 "ULL")))), (.declare .u64 "count" (some (.literal (.integer 0 "ULL")))), (.whileLoop (.binary .le (.variable "n") (.literal (.integer 2657 "ULL"))) (.block [(.assign (.variable "count") (.paren (.binary .add (.variable "count") (.call "anchor_is_prime" [(.variable "n")])))), (.assign (.variable "n") (.paren (.binary .add (.variable "n") (.literal (.integer 1 "ULL")))))])), (.returnValue (some (.variable "count")))])}

def anchor_atanh_lower_ast : Function :=
  {result := .u64, name := "anchor_atanh_lower", parameters := [(.u64, "z")], emptyVoid := false, body := (.block [(.declare .u64 "term" (some (.variable "z"))), (.declare .u64 "total" (some (.literal (.integer 0 "ULL")))), (.declare .u64 "j" (some (.literal (.integer 0 "ULL")))), (.whileLoop (.binary .lt (.variable "j") (.literal (.integer 14 "ULL"))) (.block [(.assign (.variable "total") (.paren (.binary .add (.variable "total") (.paren (.binary .div (.variable "term") (.paren (.binary .add (.paren (.binary .mul (.literal (.integer 2 "ULL")) (.variable "j"))) (.literal (.integer 1 "ULL"))))))))), (.assign (.variable "term") (.paren (.binary .div (.paren (.binary .mul (.variable "term") (.variable "z"))) (.literal (.integer 1000000000 "ULL"))))), (.assign (.variable "term") (.paren (.binary .div (.paren (.binary .mul (.variable "term") (.variable "z"))) (.literal (.integer 1000000000 "ULL"))))), (.assign (.variable "j") (.paren (.binary .add (.variable "j") (.literal (.integer 1 "ULL")))))])), (.returnValue (some (.paren (.binary .mul (.literal (.integer 2 "ULL")) (.variable "total")))))])}

def anchor_log_lower_ast : Function :=
  {result := .u64, name := "anchor_log_lower", parameters := [(.u64, "n")], emptyVoid := false, body := (.block [(.declare .u64 "power" (some (.literal (.integer 1 "ULL")))), (.declare .u64 "exponent" (some (.literal (.integer 0 "ULL")))), (.whileLoop (.binary .le (.paren (.binary .mul (.literal (.integer 2 "ULL")) (.variable "power"))) (.variable "n")) (.block [(.assign (.variable "power") (.paren (.binary .mul (.literal (.integer 2 "ULL")) (.variable "power")))), (.assign (.variable "exponent") (.paren (.binary .add (.variable "exponent") (.literal (.integer 1 "ULL")))))])), (.declare .u64 "z" (some (.paren (.binary .div (.paren (.binary .mul (.literal (.integer 1000000000 "ULL")) (.paren (.binary .sub (.variable "n") (.variable "power"))))) (.paren (.binary .add (.variable "n") (.variable "power"))))))), (.returnValue (some (.paren (.binary .add (.paren (.binary .mul (.variable "exponent") (.call "anchor_atanh_lower" [(.literal (.integer 333333333 "ULL"))]))) (.call "anchor_atanh_lower" [(.variable "z")])))))])}

def anchor_theta_lower_ast : Function :=
  {result := .u64, name := "anchor_theta_lower", parameters := [], emptyVoid := true, body := (.block [(.declare .u64 "n" (some (.literal (.integer 2 "ULL")))), (.declare .u64 "total" (some (.literal (.integer 0 "ULL")))), (.whileLoop (.binary .le (.variable "n") (.literal (.integer 2657 "ULL"))) (.block [(.ite (.binary .gt (.call "anchor_is_prime" [(.variable "n")]) (.literal (.integer 0 "ULL"))) (.block [(.assign (.variable "total") (.paren (.binary .add (.variable "total") (.call "anchor_log_lower" [(.variable "n")]))))]) none), (.assign (.variable "n") (.paren (.binary .add (.variable "n") (.literal (.integer 1 "ULL")))))])), (.returnValue (some (.variable "total")))])}

def anchor_log_2657_lower_ast : Function :=
  {result := .u64, name := "anchor_log_2657_lower", parameters := [], emptyVoid := true, body := (.block [(.returnValue (some (.call "anchor_log_lower" [(.literal (.integer 2657 "ULL"))])))])}

def anchor_harmonic_10000_lower_ast : Function :=
  {result := .u64, name := "anchor_harmonic_10000_lower", parameters := [], emptyVoid := true, body := (.block [(.declare .u64 "n" (some (.literal (.integer 1 "ULL")))), (.declare .u64 "total" (some (.literal (.integer 0 "ULL")))), (.whileLoop (.binary .le (.variable "n") (.literal (.integer 10000 "ULL"))) (.block [(.assign (.variable "total") (.paren (.binary .add (.variable "total") (.paren (.binary .div (.literal (.integer 1000000000 "ULL")) (.variable "n")))))), (.assign (.variable "n") (.paren (.binary .add (.variable "n") (.literal (.integer 1 "ULL")))))])), (.returnValue (some (.variable "total")))])}

def anchor_log_10000_lower_ast : Function :=
  {result := .u64, name := "anchor_log_10000_lower", parameters := [], emptyVoid := true, body := (.block [(.returnValue (some (.call "anchor_log_lower" [(.literal (.integer 10000 "ULL"))])))])}

def main_ast : Function :=
  {result := .int, name := "main", parameters := [], emptyVoid := true, body := (.block [(.expression (.call "printf" [(.literal (.string "%llu\n")), (.cast .ull (.call "anchor_prime_count" []))])), (.expression (.call "printf" [(.literal (.string "%llu\n")), (.cast .ull (.call "anchor_theta_lower" []))])), (.expression (.call "printf" [(.literal (.string "%llu\n")), (.cast .ull (.call "anchor_log_2657_lower" []))])), (.expression (.call "printf" [(.literal (.string "%llu\n")), (.cast .ull (.call "anchor_harmonic_10000_lower" []))])), (.expression (.call "printf" [(.literal (.string "%llu\n")), (.cast .ull (.call "anchor_log_10000_lower" []))])), (.returnValue (some (.literal (.integer 0 ""))))])}

def program : Program := [.include .stdint, .include .stdio, .function anchor_is_prime_ast, .function anchor_prime_count_ast, .function anchor_atanh_lower_ast, .function anchor_log_lower_ast, .function anchor_theta_lower_ast, .function anchor_log_2657_lower_ast, .function anchor_harmonic_10000_lower_ast, .function anchor_log_10000_lower_ast, .function main_ast]
end RHFrontier.FiniteAnchorPV
