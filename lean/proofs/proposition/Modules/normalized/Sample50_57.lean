import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 831402000 (.node 498841200 (.node 413853440 (.node 369729360 (.leaf 232792560) .empty) (.leaf 465585120)) (.node 698377680 (.leaf 665121600) (.leaf 814773960))) (.node 1222160940 (.node 1163962800 (.node 1086365280 (.leaf 931170240) .empty) (.leaf 1218737520)) (.node 1629547920 (.leaf 1502570160) (.leaf 1671873840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2715913200 (.node 2179784880 (.node 2067745680 (.node 2010481200 (.leaf 1939938000) .empty) (.leaf 2172730560)) (.node 2327925600 (.leaf 2261413440) (.leaf 2508986480))) (.node 3181498320 (.node 3103900800 (.leaf 2916753840) (.leaf 3148825680)) (.node 3491888400 (.leaf 3375492120) (.leaf 3647083440))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1841177520 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4423058640 (.node 3957473520 (.node 3854010160 (.node 3782879100 (.leaf 3724680960) .empty) (.leaf 3857705280)) (.node 4190266080 (.leaf 4023985680) (.leaf 4356546480))) (.node 5199033840 (.node 5121436320 (.leaf 4526522000) (.leaf 5182697520)) (.node 5535289760 (.leaf 5453997120) (.leaf 5587021440))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6750984240 (.node 6343597260 (.node 5936210280 (.node 5871545680 (.leaf 5786557920) .empty) (.leaf 6207801600)) (.node 6571913040 (.leaf 6544057520) (.leaf 6708658320))) (.node 6894241200 (.node 6880313440 (.leaf 6877962000) (.leaf 6884008560)) (.node 7047265680 (.leaf 6983776800) (.leaf 7216569360))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5664618960 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3691424880 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8147739600 (.node 7682154480 (.node 7538897520 (.node 7449361920 (.leaf 7385873040) .empty) (.leaf 7549130160)) (.node 7889081200 (.leaf 7861225680) (.leaf 8065577520))) (.node 8496928440 (.node 8225337120 (.leaf 8183553840) (.leaf 8458129680)) (.node 8561593040 (.leaf 8505882000) (.leaf 8768519760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9763593840 (.node 9234104880 (.node 8914585680 (.node 8904315420 (.leaf 8846117280) .empty) (.leaf 8979141600)) (.node 9311702400 (.leaf 9274945680) (.leaf 9699690000))) (.node 10475665200 (.node 10242872640 (.leaf 9906616720) (.leaf 10409153040)) (.node 10708457760 (.leaf 10575433440) (.leaf 10741713840))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8828210160 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12001749760 (.node 11308817520 (.node 11074274640 (.node 11057646600 (.leaf 10941250320) .empty) (.leaf 11251640400)) (.node 11717225520 (.leaf 11329237920) (.leaf 11872420560))) (.node 12253353840 (.node 12105213120 (.leaf 12084050160) (.leaf 12171725280)) (.node 12504286080 (.leaf 12422657520) (.leaf 12570798240))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13618364760 (.node 13210977780 (.node 12803590800 (.node 12761264880 (.leaf 12674261600) .empty) (.leaf 12958785840)) (.node 13424370960 (.leaf 13346773440) (.leaf 13601736720))) (.node 13934297520 (.node 13768017120 (.leaf 13734761040) (.leaf 13889956080)) (.node 14063409360 (.leaf 13967553600) (.leaf 14100577920))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12591961200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10786055280 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7382849760 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15696869760 (.node 15364308960 (.node 14912417520 (.node 14433138720 (.leaf 14266858320) .empty) (.leaf 14976321360)) (.node 15441906480 (.leaf 15401065680) (.leaf 15525473040))) (.node 15847801200 (.node 15771695940 (.leaf 15761425680) (.leaf 15829894080)) (.node 16114418320 (.leaf 15907491600) (.leaf 16170129360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17137113840 (.node 16786930160 (.node 16492457520 (.node 16450674240 (.leaf 16217881680) .empty) (.leaf 16610433840)) (.node 16993856880 (.leaf 16814785680) (.leaf 17126881200))) (.node 17381844480 (.node 17290138320 (.leaf 17226649440) (.leaf 17293161600)) (.node 17459442000 (.leaf 17434937520) (.leaf 17628745680))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16179082920 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18739801080 (.node 18235417200 (.node 17967353040 (.node 17925027120 (.leaf 17798049360) .empty) (.leaf 18131953840)) (.node 18468209760 (.leaf 18332414100) (.leaf 18623404800))) (.node 19140721600 (.node 18889453440 (.leaf 18804465680) (.leaf 19088989920)) (.node 19554575040 (.leaf 19476977520) (.leaf 19787367600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20893132260 (.node 20652025680 (.node 20319464880 (.node 20252952720 (.leaf 20149489360) .empty) (.leaf 20485745280)) (.node 20818306080 (.leaf 20718537840) (.leaf 20822001200))) (.node 21028927920 (.node 20951330400 (.leaf 20910249360) (.leaf 20984586480)) (.node 21494513040 (.leaf 21300519240) (.leaf 21527185680))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19813233440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17781770160 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22736073360 (.node 22414597920 (.node 22167024880 (.node 22082037120 (.leaf 21759257520) .empty) (.leaf 22348085760)) (.node 22608265680 (.leaf 22503280800) (.leaf 22665530160))) (.node 23046463440 (.node 22839536720 (.leaf 22834833840) (.leaf 23004137520)) (.node 23342744880 (.leaf 23173441200) (.leaf 23453850420))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24177170160 (.node 23844609360 (.node 23589646080 (.node 23561057520 (.leaf 23512048560) .empty) (.leaf 23744841120)) (.node 23977633680 (.leaf 23861237400) (.leaf 24010889760))) (.node 24792407640 (.node 24443218800 (.leaf 24210426240) (.leaf 24479033040)) (.node 24934669760 (.leaf 24801361200) (.leaf 25063998960))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23457273840 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 52145533440 (.node 51473021600 (.node 25607181600 (.node 25446017520 (.leaf 25219194000) .empty) (.leaf 51339713040)) (.node 51757545840 (.leaf 51662041200) (.leaf 51984369360))) (.node 52552920420 (.node 52223130960 (.leaf 52157785680) (.leaf 52306697520)) (.node 52688716080 (.leaf 52629025680) (.leaf 52951353840))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 53908105680 (.node 53596010160 (.node 53542288800 (.node 53273682000 (.leaf 53231898720) .empty) (.leaf 53575544880)) (.node 53775081360 (.leaf 53741825280) (.leaf 53891477640))) (.node 54191657520 (.node 54074386080 (.leaf 54007873920) (.leaf 54163068960)) (.node 54409970160 (.leaf 54240666480) (.leaf 54579273840))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 52960307400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 25123689360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21572110560 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14200346160 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 55404629280 (.node 55087184880 (.node 54917881200 (.node 54913178320 (.leaf 54748577520) .empty) (.leaf 55016641680)) (.node 55249434240 (.leaf 55144449360) (.leaf 55338117120))) (.node 55993457520 (.node 55670677920 (.node 55585690160 (.leaf 55521025560) .empty) (.leaf 55870214400)) (.node 56258202000 (.leaf 56180604480) (.leaf 56452195800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 57499762320 (.node 57034177200 (.node 56859582780 (.node 56842465680 (.leaf 56768128560) .empty) (.leaf 56930713840)) (.node 57266969760 (.leaf 57100689360) (.leaf 57433250160))) (.node 58275737520 (.node 57691473840 (.leaf 57603225680) (.leaf 57939481600)) (.node 58611993440 (.leaf 58283905680) (.leaf 58663725120))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 56723787120 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 59785362000 (.node 59420300940 (.node 59129310240 (.node 59012913960 (.leaf 58948249360) .empty) (.leaf 59284505280)) (.node 59616058320 (.leaf 59517297840) (.leaf 59620761200))) (.node 60293273040 (.node 59954665680 (.leaf 59827687920) (.leaf 60123969360)) (.node 60370870560 (.leaf 60317777520) (.leaf 60459553440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 61534833360 (.node 60958394640 (.node 60758858160 (.node 60625833840 (.leaf 60615601200) .empty) (.leaf 60937929360)) (.node 61260257520 (.leaf 60965784880) (.leaf 61302040800))) (.node 61845223440 (.node 61582585680 (.leaf 61573632120) (.leaf 61638296720)) (.node 61922820960 (.leaf 61904913840) (.leaf 61981019100))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 60526065600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 58863261600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 63485856720 (.node 62549570160 (.node 62310808560 (.node 62227242000 (.leaf 62055845280) .empty) (.leaf 62388406080)) (.node 62840297520 (.leaf 62776393680) (.leaf 63319576320))) (.node 63733429760 (.node 63652137120 (.leaf 63552368880) (.leaf 63689305680)) (.node 63818417520 (.leaf 63785161440) (.leaf 63862758960))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 64793929200 (.node 64410025680 (.node 64150978320 (.node 64134350280 (.leaf 64017954000) .empty) (.leaf 64405941600)) (.node 64538313840 (.leaf 64483539120) (.leaf 64541737260))) (.node 65160753840 (.node 64991450160 (.leaf 64949124240) (.leaf 65078453440)) (.node 65330057520 (.leaf 65181916800) (.leaf 65499361200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 63984697920 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 66695068440 (.node 66345879600 (.node 65880294480 (.node 65668664880 (.leaf 65647501920) .empty) (.leaf 66035489520)) (.node 66443897520 (.leaf 66423477120) (.leaf 66501074640))) (.node 67044257280 (.node 66966659760 (.leaf 66811464720) (.leaf 67011001200)) (.node 67173586480 (.leaf 67102455420) (.leaf 67177281600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 68984195280 (.node 68518610160 (.node 67846098320 (.node 67509842400 (.leaf 67343562000) .empty) (.leaf 68441012640)) (.node 68838129360 (.leaf 68773573440) (.leaf 68906597760))) (.node 69294585360 (.node 69246833040 (.leaf 69191122000) (.leaf 69255786600)) (.node 69569161200 (.leaf 69527377920) (.leaf 69687137520))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 67277049840 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 65580989760 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 61991289360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 70369865280 (.node 70203584880 (.node 70197538320 (.node 70070560560 (.leaf 69891489360) .empty) (.leaf 70199889760)) (.node 70303353120 (.leaf 70213817520) (.leaf 70366842000))) (.node 70768938240 (.node 70702426080 (.leaf 70536145680) (.leaf 70705449360)) (.node 70868706480 (.leaf 70858473840) (.leaf 70872401600))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 71816504760 (.node 71409117780 (.node 71208657520 (.node 71180802000 (.leaf 71001730800) .empty) (.leaf 71385153840)) (.node 71544913440 (.leaf 71503130160) (.leaf 71777706000))) (.node 72165693600 (.node 71966157120 (.leaf 71881169360) (.leaf 72088096080)) (.node 72553681200 (.leaf 72298717920) (.leaf 72570017520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 70874753040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 73969835940 (.node 73728729360 (.node 73396168560 (.node 73329656400 (.leaf 73226193040) .empty) (.leaf 73562448960)) (.node 73895009760 (.leaf 73795241520) (.leaf 73898704880))) (.node 74260826640 (.node 74061290160 (.leaf 74028034080) (.leaf 74105631600)) (.node 74571216720 (.leaf 74377222920) (.leaf 74648814240))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 76080841200 (.node 75579984480 (.node 75491301600 (.node 75424789440 (.leaf 75191996880) .empty) (.leaf 75572930160)) (.node 75742233840 (.leaf 75684969360) (.leaf 75911537520))) (.node 76533977520 (.node 76250144880 (.leaf 76123167120) (.leaf 76530554100)) (.node 76662265680 (.leaf 76588752240) (.leaf 76666349760))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 75036801840 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 72631278720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 77519922480 (.node 77253873840 (.node 77054337360 (.node 76937941080 (.leaf 76921313040) .empty) (.leaf 77087593440)) (.node 77338861600 (.leaf 77287129920) (.leaf 77382985680))) (.node 78011373440 (.node 77752715040 (.leaf 77586434640) (.leaf 77985507600)) (.node 78231993840 (.leaf 78200393040) (.leaf 78295897680))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 79227067920 (.node 79016446080 (.node 78761482800 (.node 78696137520 (.leaf 78683885280) .empty) (.leaf 78845049360)) (.node 79149470400 (.leaf 79091272260) (.leaf 79167377520))) (.node 79770250560 (.node 79498659240 (.leaf 79489705680) (.leaf 79537458000)) (.node 80106506480 (.leaf 79812033840) (.leaf 80113896720))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 78522721200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 80948322000 (.node 80546225760 (.node 80446457520 (.node 80313433200 (.leaf 80280177120) .empty) (.leaf 80456690160)) (.node 80701420800 (.leaf 80612737920) (.leaf 80779018320))) (.node 81451530160 (.node 81244603440 (.leaf 81117625680) (.leaf 81286929360)) (.node 81554993520 (.leaf 81456233040) (.leaf 81651990420))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 82990547640 (.node 82408566240 (.node 82124042000 (.node 82059377400 (.leaf 81942981120) .empty) (.leaf 82209029760)) (.node 82788385680 (.leaf 82531809360) (.leaf 82796553840))) (.node 83469065680 (.node 83262138960 (.leaf 83132809760) (.leaf 83380817520)) (.node 83639041200 (.leaf 83572529040) (.leaf 83805321600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 81787786080 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 80134362000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 76821544800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 69863633840 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 54706251600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 50 57 27702314640) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (50 * maximumGapScale : ℕ) 21
      (57 * (maximumGapScale / 10) : ℕ) 83805321600 =
      [0, 0, 12105213120, 12105213120, 19321782480, 19321782480, 33289336080, 33289336080, 34453298880, 34453298880, 43532208720, 43532208720, 46558512000, 64017954000, 64017954000, 67044257280, 67044257280, 94746571920, 94746571920, 109878088320, 109878088320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 50 57 83805321600 = 27702314640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 50 57 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 50 57 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 50 57 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 50 57 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 50 57 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 50 57 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 50 57 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 50 57 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 50 57 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 50 57 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 50 57 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 50 57 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 50 57 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 50 57 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 50 57 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 50 57 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 50 57 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 50 57 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 50 57 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 50 57 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 50 57 20 phases = true := by
  decide +kernel

theorem exactSample_50_57 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((57 : ℕ) : ℝ)/10) =
      ((27702314640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 50 57 (by decide) 27702314640 83805321600 phases ?_ phasesBound witnessGap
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
