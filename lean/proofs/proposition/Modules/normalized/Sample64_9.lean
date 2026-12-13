import NatCertificate

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 20175355200 =
      [0, 931170240, 2483120640, 34763688960, 34763688960, 35694859200, 51835143360, 52145533440, 52223130960, 54085471440, 69604975440, 94436181840, 95677742160, 99324825600, 100255995840, 101497556160, 119888168400, 120508948560, 126716750160, 128579090640, 144719374800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 9 20175355200 = 32280568320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 64 9 0 32280568320 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 64 9 1 32280568320 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 64 9 2 32280568320 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 64 9 3 32280568320 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 64 9 4 32280568320 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 64 9 5 32280568320 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 64 9 6 32280568320 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 64 9 7 32280568320 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 64 9 8 32280568320 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 64 9 9 32280568320 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 64 9 10 32280568320 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 64 9 11 32280568320 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 64 9 12 32280568320 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 64 9 13 32280568320 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 64 9 14 32280568320 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 64 9 15 32280568320 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 64 9 16 32280568320 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 64 9 17 32280568320 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 64 9 18 32280568320 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 64 9 19 32280568320 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 64 9 20 32280568320 = true := by
  decide +kernel

theorem exactSample_64_9 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((32280568320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 64 9 (by decide) 32280568320 20175355200 ?_ witnessGap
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
