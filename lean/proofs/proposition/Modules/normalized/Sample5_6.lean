import NatCertificate

private theorem witnessPoints :
    intSortedPoints (5 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 565353360 =
      [0, 332560800, 1030938480, 1596291840, 2860022880, 3159327600, 4522826880, 4921899840, 5753301840, 5853070080, 5986094400, 8812861200, 8812861200, 9012397680, 9078909840, 9311702400, 9677519280, 9810543600, 10309384800, 10841482080, 11007762480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 5 6 565353360 = 2826766800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 5 6 0 2826766800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 5 6 1 2826766800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 5 6 2 2826766800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 5 6 3 2826766800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 5 6 4 2826766800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 5 6 5 2826766800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 5 6 6 2826766800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 5 6 7 2826766800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 5 6 8 2826766800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 5 6 9 2826766800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 5 6 10 2826766800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 5 6 11 2826766800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 5 6 12 2826766800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 5 6 13 2826766800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 5 6 14 2826766800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 5 6 15 2826766800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 5 6 16 2826766800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 5 6 17 2826766800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 5 6 18 2826766800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 5 6 19 2826766800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 5 6 20 2826766800 = true := by
  decide +kernel

theorem exactSample_5_6 :
    ramseyMaxGap ((5 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((2826766800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 5 6 (by decide) 2826766800 565353360 ?_ witnessGap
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
