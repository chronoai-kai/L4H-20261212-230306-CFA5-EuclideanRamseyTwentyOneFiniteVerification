import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (128 * (maximumGapScale / 10) : ℕ) 76588752240 =
      [0, 2560718160, 14200346160, 16993856880, 29797447680, 43066623600, 71234523360, 71234523360, 71700108480, 79149470400, 80313433200, 80546225760, 95444949600, 97772875200, 101264763600, 104989444560, 105920614800, 117094657680, 118956998160, 120120960960, 121052131200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 128 76588752240 = 28167899760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 128 0 28167899760 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 128 1 28167899760 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 128 2 28167899760 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 128 3 28167899760 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 128 4 28167899760 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 128 5 28167899760 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 128 6 28167899760 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 128 7 28167899760 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 128 8 28167899760 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 128 9 28167899760 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 128 10 28167899760 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 128 11 28167899760 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 128 12 28167899760 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 128 13 28167899760 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 128 14 28167899760 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 128 15 28167899760 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 128 16 28167899760 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 128 17 28167899760 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 128 18 28167899760 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 128 19 28167899760 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 128 20 28167899760 = true := by
  decide +kernel

theorem exactSample_53_128 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((128 : ℕ) : ℝ)/10) =
      ((28167899760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 128 (by decide) 28167899760 76588752240 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
