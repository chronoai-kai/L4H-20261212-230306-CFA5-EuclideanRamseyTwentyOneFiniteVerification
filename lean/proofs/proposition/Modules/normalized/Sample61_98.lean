import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (98 * (maximumGapScale / 10) : ℕ) 85434869520 =
      [0, 3259095840, 3957473520, 12570798240, 16761064320, 21882500640, 33754921200, 34918884000, 48653645040, 81244603440, 81244603440, 86133247200, 91720268640, 100100800800, 106386199920, 117560242800, 128501493120, 130131041040, 130363833600, 133855722000, 138511573200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 98 85434869520 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 98 0 32590958400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 98 1 32590958400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 98 2 32590958400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 98 3 32590958400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 98 4 32590958400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 98 5 32590958400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 98 6 32590958400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 98 7 32590958400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 98 8 32590958400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 98 9 32590958400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 98 10 32590958400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 98 11 32590958400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 98 12 32590958400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 98 13 32590958400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 98 14 32590958400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 98 15 32590958400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 98 16 32590958400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 98 17 32590958400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 98 18 32590958400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 98 19 32590958400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 98 20 32590958400 = true := by
  decide +kernel

theorem exactSample_61_98 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((98 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 98 (by decide) 32590958400 85434869520 ?_ witnessGap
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
