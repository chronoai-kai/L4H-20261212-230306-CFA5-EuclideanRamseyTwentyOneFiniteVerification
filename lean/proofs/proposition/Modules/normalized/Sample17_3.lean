import NatCertificate

private theorem witnessPoints :
    intSortedPoints (17 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 23408585200 =
      [0, 724243520, 2638315680, 4397192800, 5483558080, 6207801600, 9777287520, 10294604320, 12674261600, 12984651680, 13915821920, 14174480320, 14277943680, 15467772320, 15467772320, 23796572800, 25141596480, 29538789280, 32280568320, 33418665280, 39367808480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 17 3 23408585200 = 8328800480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 17 3 0 8328800480 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 17 3 1 8328800480 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 17 3 2 8328800480 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 17 3 3 8328800480 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 17 3 4 8328800480 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 17 3 5 8328800480 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 17 3 6 8328800480 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 17 3 7 8328800480 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 17 3 8 8328800480 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 17 3 9 8328800480 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 17 3 10 8328800480 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 17 3 11 8328800480 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 17 3 12 8328800480 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 17 3 13 8328800480 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 17 3 14 8328800480 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 17 3 15 8328800480 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 17 3 16 8328800480 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 17 3 17 8328800480 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 17 3 18 8328800480 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 17 3 19 8328800480 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 17 3 20 8328800480 = true := by
  decide +kernel

theorem exactSample_17_3 :
    ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((8328800480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 17 3 (by decide) 8328800480 23408585200 ?_ witnessGap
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
