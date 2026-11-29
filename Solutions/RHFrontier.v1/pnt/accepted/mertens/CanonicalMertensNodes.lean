/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier research team
-/
import CanonicalMertens

theorem RHReciprocalMertens.v1.challenge_bound
    (rh_v1_hypothesis : RH.v1.hypothesis)
    (bfknwreciprocal_v1_prop_15 : BFKNWReciprocal.v1.prop_15)
    (mertensrh_v1_bfknw21 : MertensRH.v1.bfknw21)
    (leenosalrhtheta_v1_theta_error : LeeNosalRHTheta.v1.theta_error) :
    RHReciprocalMertens.v1.bound :=
  RHFrontier.CanonicalMertens.bound rh_v1_hypothesis bfknwreciprocal_v1_prop_15 mertensrh_v1_bfknw21 leenosalrhtheta_v1_theta_error

theorem RHReciprocalMertens.v1.challenge_strict_portfolio : RHReciprocalMertens.v1.strict_portfolio :=
  RHFrontier.CanonicalMertens.strict_portfolio

theorem RHReciprocalMertens.v1.challenge_exact_paper_gain : RHReciprocalMertens.v1.exact_paper_gain :=
  RHFrontier.CanonicalMertens.exact_gain

theorem RHReciprocalMertens.v1.challenge_actual_improves
    (rh_v1_hypothesis : RH.v1.hypothesis)
    (bfknwreciprocal_v1_prop_15 : BFKNWReciprocal.v1.prop_15)
    (mertensrh_v1_bfknw21 : MertensRH.v1.bfknw21)
    (leenosalrhtheta_v1_theta_error : LeeNosalRHTheta.v1.theta_error) :
    RHReciprocalMertens.v1.actual_improves :=
  RHFrontier.CanonicalMertens.actual rh_v1_hypothesis bfknwreciprocal_v1_prop_15 mertensrh_v1_bfknw21 leenosalrhtheta_v1_theta_error

theorem RHReciprocalMertens.v1.challenge_finite_bound
    (rh_v1_hypothesis : RH.v1.hypothesis)
    (bfknwreciprocal_v1_prop_15 : BFKNWReciprocal.v1.prop_15)
    (mertensrh_v1_bfknw21 : MertensRH.v1.bfknw21)
    (finitethetasafe_v1_bounds : FiniteThetaSafe.v1.bounds) :
    RHReciprocalMertens.v1.finite_bound :=
  RHFrontier.CanonicalMertens.finite_bound rh_v1_hypothesis bfknwreciprocal_v1_prop_15 mertensrh_v1_bfknw21 finitethetasafe_v1_bounds

theorem RHReciprocalMertens.v1.challenge_finite_strict : RHReciprocalMertens.v1.finite_strict :=
  RHFrontier.CanonicalMertens.finite_strict

theorem RHReciprocalMertens.v1.challenge_unit_bound
    (rh_v1_hypothesis : RH.v1.hypothesis)
    (bfknwreciprocal_v1_prop_15 : BFKNWReciprocal.v1.prop_15)
    (mertensrh_v1_bfknw21 : MertensRH.v1.bfknw21)
    (leenosalrhtheta_v1_theta_error : LeeNosalRHTheta.v1.theta_error) :
    RHReciprocalMertens.v1.unit_bound :=
  RHFrontier.CanonicalMertens.unit_bound rh_v1_hypothesis bfknwreciprocal_v1_prop_15 mertensrh_v1_bfknw21 leenosalrhtheta_v1_theta_error

theorem RHReciprocalMertens.v1.challenge_bound_from2657
    (rh_v1_hypothesis : RH.v1.hypothesis)
    (bfknwreciprocal_v1_prop_15 : BFKNWReciprocal.v1.prop_15)
    (mertensrh_v1_bfknw21 : MertensRH.v1.bfknw21)
    (leenosalrhtheta_v1_theta_error : LeeNosalRHTheta.v1.theta_error) :
    RHReciprocalMertens.v1.bound_from2657 :=
  RHFrontier.CanonicalMertens.from2657 rh_v1_hypothesis bfknwreciprocal_v1_prop_15 mertensrh_v1_bfknw21 leenosalrhtheta_v1_theta_error
