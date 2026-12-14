import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1199777040 (.node 853572720 (.node 698377680 (.node 565353360 (.leaf 25865840) .empty) (.leaf 756575820)) (.node 1134863730 (.leaf 862701840) (.leaf 1163962800))) (.node 1629547920 (.node 1307219760 (.leaf 1230474960) (.leaf 1513151640)) (.node 1745944200 (.leaf 1707145440) (.leaf 1862340480))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2871108240 (.node 2668160880 (.node 2560718160 (.leaf 2095133040) (.leaf 2660486400)) (.node 2760254640 (.leaf 2715913200) (.leaf 2851708860))) (.node 3467383920 (.node 3382338960 (.leaf 3026303280) (.leaf 3388425040)) (.node 3724680960 (.leaf 3608284680) (.leaf 3802278480))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1901139240 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4888643760 (.node 4216131920 (.node 4090497840 (.node 4029102000 (.leaf 3996272280) .empty) (.leaf 4190266080)) (.node 4741616880 (.leaf 4629985360) (.leaf 4755619440))) (.node 5354228880 (.node 5043838800 (.leaf 4946841900) (.leaf 5052967920)) (.node 5497485840 (.leaf 5420741040) (.leaf 5520509280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6725118400 (.node 6052606560 (.node 5871545680 (.leaf 5819814000) (.leaf 5897411520)) (.node 6285399120 (.leaf 6091405320) (.leaf 6723596880))) (.node 6950520720 (.node 6850752480 (.leaf 6750984240) (.leaf 6858426960)) (.node 7061374320 (.leaf 7041974940) (.leaf 7216569360))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5703417720 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3957473520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8406398000 (.node 8280763920 (.node 8147739600 (.node 7992544560 (.leaf 7615642320) .empty) (.leaf 8186538360)) (.node 8380532160 (.leaf 8326810800) (.leaf 8394225840))) (.node 8945885520 (.node 8758820070 (.leaf 8613324720) (.leaf 8820251440)) (.node 9137107980 (.leaf 9078909840) (.leaf 9234104880))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10242872640 (.node 10010080080 (.node 9687751920 (.leaf 9611007120) (.leaf 9710775360)) (.node 10087677600 (.leaf 10061811760) (.leaf 10206115920))) (.node 10913862960 (.node 10475665200 (.leaf 10281671400) (.leaf 10853953110)) (.node 11140786800 (.leaf 11048693040) (.leaf 11156135760))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9544494960 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12471030000 (.node 11805908400 (.node 11480348880 (.node 11406835440 (.leaf 11251640400) .empty) (.leaf 11743091360)) (.node 12338005680 (.leaf 12182810640) (.leaf 12376804440))) (.node 12596664080 (.node 12570798240 (.leaf 12517076880) (.leaf 12584491920)) (.node 12949086150 (.leaf 12803590800) (.leaf 13269175920))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14252077840 (.node 13838224400 (.node 13579566000 (.leaf 13424370960) (.leaf 13734761040)) (.node 13901041440 (.leaf 13878018000) (.leaf 14000809680))) (.node 14471937480 (.node 14277943680 (.leaf 14255120880) (.leaf 14433138720)) (.node 14665931280 (.leaf 14549535000) (.leaf 15044219190))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13327374060 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11232241020 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7578691120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16528271760 (.node 15907491600 (.node 15422507100 (.node 15346401840 (.leaf 15331052880) .empty) (.leaf 15597101520)) (.node 15933357440 (.leaf 15925749840) (.leaf 15996174480))) (.node 16761064320 (.node 16661296080 (.leaf 16567070520) (.leaf 16707342960)) (.node 16993856880 (.leaf 16944847920) (.leaf 17139352230))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18219080880 (.node 17925027120 (.node 17614637040 (.leaf 17517640140) (.leaf 17769832080)) (.node 18175726800 (.leaf 18091307520) (.leaf 18191075760))) (.node 18662203560 (.node 18445386960 (.leaf 18442343920) (.leaf 18623404800)) (.node 19270050800 (.leaf 18856197360) (.leaf 19521318960))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17459442000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20951330400 (.node 20252952720 (.node 20097757680 (.node 19942562640 (.leaf 19787367600) .empty) (.leaf 20116015920)) (.node 20851562160 (.leaf 20718537840) (.leaf 20897609040))) (.node 42135453360 (.node 42063824880 (.leaf 42002429040) (.leaf 42102197280)) (.node 42368245920 (.leaf 42290648400) (.leaf 42484642200))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 43532208720 (.node 43241218020 (.node 42862930110 (.leaf 42710587920) (.leaf 43066623600)) (.node 43424766000 (.leaf 43377013680) (.leaf 43432440480))) (.node 44230586400 (.node 43997793840 (.leaf 43899775920) (.leaf 44197330320)) (.node 44385781440 (.leaf 44381216880) (.leaf 44463378960))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 42704501840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19536667920 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 45527573520 (.node 45174008880 (.node 44928964080 (.node 44893149840 (.leaf 44862451920) .empty) (.leaf 44958063150)) (.node 45336351060 (.leaf 45239354160) (.leaf 45394549200))) (.node 46192695120 (.node 46051845840 (.leaf 45549744240) (.leaf 46067061040)) (.node 46292463360 (.leaf 46254090960) (.leaf 46480914480))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 48188059920 (.node 47308621360 (.node 46894767920 (.leaf 46674908280) (.leaf 47053196190)) (.node 47567279760 (.leaf 47431484100) (.leaf 47722474800))) (.node 48576047520 (.node 48550181680 (.leaf 48387596400) (.leaf 48571482960)) (.node 48770041320 (.leaf 48653645040) (.leaf 48886437600))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 46558512000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 49740010320 (.node 49403754400 (.node 49083415920 (.leaf 49052718000) (.leaf 49148329230)) (.node 49526617140 (.leaf 49429620240) (.leaf 49584815280))) (.node 50444357040 (.node 50242111920 (.leaf 50050400400) (.leaf 50257327120)) (.node 50551799760 (.leaf 50482729440) (.leaf 50582497680))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 51447155760 (.node 50981570640 (.node 50748778080 (.leaf 50671180560) (.leaf 50865174360)) (.node 51085034000 (.leaf 51059168160) (.leaf 51247619280))) (.node 52577862480 (.node 51912740880 (.leaf 51498887440) (.leaf 52378326000)) (.node 52766313600 (.leaf 52740447760) (.leaf 52843911120))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 50638507920 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 48964035120 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 44579775240 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15079784720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 54085471440 (.node 53342752320 (.node 53242984080 (.node 53154301200 (.leaf 53076703680) .empty) (.leaf 53273682000)) (.node 53775081360 (.leaf 53583369840) (.leaf 53930276400))) (.node 54742065840 (.node 54421727360 (.leaf 54240666480) (.leaf 54672995520)) (.node 54861446640 (.leaf 54772763760) (.leaf 54939044160))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 56393997660 (.node 55437885360 (.node 55249434240 (.leaf 55171836720) (.leaf 55275300080)) (.node 56103006960 (.leaf 55637421840) (.leaf 56258202000))) (.node 56930713840 (.node 56568592080 (.leaf 56516860400) (.leaf 56772285570)) (.node 57034177200 (.leaf 56956579680) (.leaf 57150573480))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 55055440440 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 58275737520 (.node 57571390800 (.node 57433250160 (.node 57377239920 (.leaf 57344567280) .empty) (.leaf 57533018400)) (.node 57758420720 (.leaf 57632786640) (.leaf 57773635920))) (.node 58611993440 (.node 58489130700 (.leaf 58430932560) (.leaf 58586127600)) (.node 58867418610 (.leaf 58651472880) (.leaf 58932331920))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 60393041280 (.node 59444264880 (.node 59362102800 (.leaf 59245706520) (.leaf 59439700320)) (.node 59827687920 (.leaf 59628151440) (.leaf 60293273040))) (.node 60962551650 (.node 60448468080 (.leaf 60400715760) (.leaf 60584263740)) (.node 61120979920 (.leaf 61114893840) (.leaf 61340839560))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 58963029840 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 57266969760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 62621198640 (.node 61823052720 (.node 61723284480 (.node 61690028400 (.leaf 61534833360) .empty) (.leaf 61761656880)) (.node 62466003600 (.leaf 61948686800) (.leaf 62488174320))) (.node 63086783760 (.node 62776393680 (.leaf 62679396780) (.leaf 63057684690)) (.node 63153295920 (.leaf 63122598000) (.leaf 63435972600))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 64583307360 (.node 63818417520 (.node 63634530960 (.leaf 63629966400) (.leaf 63785161440)) (.node 64115971920 (.leaf 64017954000) (.leaf 64483539120))) (.node 64793929200 (.node 64638734160 (.leaf 64590981840) (.leaf 64774529820)) (.node 65152817730 (.leaf 64949124240) (.leaf 65305159920))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 63552368880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 66013318800 (.node 65763898200 (.node 65647501920 (.node 65531105640 (.leaf 65390204880) .empty) (.leaf 65725099440)) (.node 65919093240 (.leaf 65880294480) (.leaf 65951922960))) (.node 66811464720 (.node 66138952880 (.leaf 66113087040) (.leaf 66678440400)) (.node 66966659760 (.leaf 66869662860) (.leaf 66975788880))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 68208220080 (.node 67742634960 (.node 67420306800 (.leaf 67343562000) (.leaf 67626238680)) (.node 67975427520 (.leaf 67820232480) (.leaf 68014226280))) (.node 68773573440 (.node 68647939360 (.leaf 68646417840) (.leaf 68673805200)) (.node 68873341680 (.leaf 68781247920) (.leaf 68964795900))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 67277049840 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 65311246000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 61457235840 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 70142189040 (.node 69837768000 (.node 69538463280 (.node 69501512080 (.leaf 69139390320) .empty) (.leaf 69721371720)) (.node 70070560560 (.leaf 69915365520) (.leaf 70109359320))) (.node 70329218960 (.node 70249631760 (.leaf 70203584880) (.leaf 70303353120)) (.node 70854703920 (.leaf 70743072400) (.leaf 70868706480))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 71932901040 (.node 71467315920 (.node 71156925840 (.leaf 71059928940) (.leaf 71166054960)) (.node 71610572880 (.leaf 71533828080) (.leaf 71633596320))) (.node 72165693600 (.node 72010498560 (.leaf 71984632720) (.leaf 72128936880)) (.node 72398486160 (.leaf 72204492360) (.leaf 72776774070))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 71001730800 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 73728729360 (.node 73063607760 (.node 72963839520 (.node 72864071280 (.leaf 72838205440) .empty) (.leaf 72971514000)) (.node 73174461360 (.leaf 73155061980) (.leaf 73329656400))) (.node 74393850960 (.node 74260826640 (.leaf 74105631600) (.leaf 74299625400)) (.node 74493619200 (.leaf 74439897840) (.leaf 74507312880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 75761045360 (.node 75250195020 (.node 74871907110 (.leaf 74726411760) (.leaf 75191996880)) (.node 75657582000 (.leaf 75347191920) (.leaf 75724094160))) (.node 76174898800 (.node 75823862400 (.leaf 75800838960) (.leaf 75923630640)) (.node 76200764640 (.leaf 76177941840) (.leaf 76355959680))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 74519485040 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 72836683920 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 77830312560 (.node 77269222800 (.node 77002605680 (.node 76967040150 (.leaf 76588752240) .empty) (.leaf 77253873840)) (.node 77519922480 (.leaf 77345328060) (.leaf 77593435920))) (.node 78451092720 (.node 77918995440 (.leaf 77856178400) (.leaf 78295897680)) (.node 78567489000 (.leaf 78489891480) (.leaf 78584117040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 79440461100 (.node 78867668880 (.node 78697578960 (.leaf 78683885280) (.leaf 78709751120)) (.node 79062173190 (.leaf 78916677840) (.leaf 79382262960))) (.node 79951311440 (.node 79692653040 (.leaf 79537458000) (.leaf 79847848080)) (.node 80014128480 (.leaf 79991105040) (.leaf 80098547760))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 78630163920 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 81444139920 (.node 80585024520 (.node 80368207920 (.leaf 80365164880) (.leaf 80546225760)) (.node 81157306230 (.leaf 80779018320) (.leaf 81192871760))) (.node 81865383600 (.node 81535594140 (.leaf 81459488880) (.leaf 81710188560)) (.node 82038836880 (.leaf 82020578640) (.leaf 82109261520))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 83727724080 (.node 82874151360 (.node 82774383120 (.leaf 82680157560) (.leaf 82820430000)) (.node 83572529040 (.leaf 83106943920) (.leaf 83709465840))) (.node 84304162800 (.node 84038114160 (.leaf 83882919120) (.leaf 84288813840)) (.node 84555430960 (.leaf 84332167920) (.leaf 84969284400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 82641358800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 80113896720 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 76394758440 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 68984195280 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 52960307400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 55 133 30030240240) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (133 * (maximumGapScale / 10) : ℕ) 20951330400 =
      [0, 0, 698377680, 698377680, 17459442000, 17459442000, 23279256000, 27469522080, 27469522080, 40040320320, 40040320320, 42601038480, 42601038480, 60991650720, 60991650720, 76123167120, 76123167120, 90323513280, 90323513280, 120353753520, 120353753520] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 133 20951330400 = 30030240240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 55 133 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 55 133 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 55 133 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 55 133 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 55 133 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 55 133 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 55 133 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 55 133 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 55 133 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 55 133 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 55 133 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 55 133 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 55 133 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 55 133 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 55 133 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 55 133 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 55 133 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 55 133 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 55 133 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 55 133 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 55 133 20 phases = true := by
  decide +kernel

theorem exactSample_55_133 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((133 : ℕ) : ℝ)/10) =
      ((30030240240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 55 133 (by decide) 30030240240 20951330400 phases ?_ phasesBound witnessGap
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
