/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
import GoldbachDirect.Correspondence.Specification
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace ButheRepair.MomentPV
open GoldbachDirect
def buthe_is_prime_ast : Function :=
  {result := .u64, name := "buthe_is_prime", parameters := [(.u64, "n")], emptyVoid := false, body := (.block [(.ite (.binary .lt (.variable "n") (.literal (.integer 2 "ULL"))) (.block [(.returnValue (some (.literal (.integer 0 "ULL"))))]) none), (.declare .u64 "p" (some (.literal (.integer 2 "ULL")))), (.whileLoop (.binary .le (.variable "p") (.paren (.binary .div (.variable "n") (.variable "p")))) (.block [(.ite (.binary .eq (.paren (.binary .mod (.variable "n") (.variable "p"))) (.literal (.integer 0 "ULL"))) (.block [(.returnValue (some (.literal (.integer 0 "ULL"))))]) none), (.assign (.variable "p") (.paren (.binary .add (.variable "p") (.literal (.integer 1 "ULL")))))])), (.returnValue (some (.literal (.integer 1 "ULL"))))])}

def prime_block_moment_ast : Function :=
  {result := .u64, name := "prime_block_moment", parameters := [(.u64, "lo"), (.u64, "len")], emptyVoid := false, body := (.block [(.ite (.binary .lt (.variable "lo") (.literal (.integer 2 "ULL"))) (.block [(.returnValue (some (.literal (.integer 18446744073709551615 "ULL"))))]) none), (.ite (.binary .gt (.variable "lo") (.literal (.integer 10000000 "ULL"))) (.block [(.returnValue (some (.literal (.integer 18446744073709551615 "ULL"))))]) none), (.ite (.binary .eq (.variable "len") (.literal (.integer 0 "ULL"))) (.block [(.returnValue (some (.literal (.integer 18446744073709551615 "ULL"))))]) none), (.ite (.binary .gt (.variable "len") (.literal (.integer 1024 "ULL"))) (.block [(.returnValue (some (.literal (.integer 18446744073709551615 "ULL"))))]) none), (.ite (.binary .gt (.variable "len") (.paren (.binary .sub (.literal (.integer 10000001 "ULL")) (.variable "lo")))) (.block [(.returnValue (some (.literal (.integer 18446744073709551615 "ULL"))))]) none), (.declare .u64 "i" (some (.literal (.integer 0 "ULL")))), (.declare .u64 "n" (some (.variable "lo"))), (.declare .u64 "count" (some (.literal (.integer 0 "ULL")))), (.declare .u64 "total" (some (.literal (.integer 0 "ULL")))), (.whileLoop (.binary .lt (.variable "i") (.variable "len")) (.block [(.ite (.binary .gt (.call "buthe_is_prime" [(.variable "n")]) (.literal (.integer 0 "ULL"))) (.block [(.assign (.variable "count") (.paren (.binary .add (.variable "count") (.literal (.integer 1 "ULL"))))), (.assign (.variable "total") (.paren (.binary .add (.variable "total") (.variable "n"))))]) none), (.assign (.variable "n") (.paren (.binary .add (.variable "n") (.literal (.integer 1 "ULL"))))), (.assign (.variable "i") (.paren (.binary .add (.variable "i") (.literal (.integer 1 "ULL")))))])), (.returnValue (some (.paren (.binary .add (.paren (.binary .mul (.variable "count") (.literal (.integer 100000000000000 "ULL")))) (.variable "total")))))])}

def prime_block_example_ast : Function :=
  {result := .u64, name := "prime_block_example", parameters := [], emptyVoid := true, body := (.block [(.returnValue (some (.call "prime_block_moment" [(.literal (.integer 12001 "ULL")), (.literal (.integer 1024 "ULL"))])))])}

def main_ast : Function :=
  {result := .int, name := "main", parameters := [], emptyVoid := true, body := (.block [(.expression (.call "printf" [(.literal (.string "%llu\n")), (.cast .ull (.call "prime_block_example" []))])), (.returnValue (some (.literal (.integer 0 ""))))])}

def program : Program := [.include .stdint, .include .stdio, .function buthe_is_prime_ast, .function prime_block_moment_ast, .function prime_block_example_ast, .function main_ast]
end ButheRepair.MomentPV
