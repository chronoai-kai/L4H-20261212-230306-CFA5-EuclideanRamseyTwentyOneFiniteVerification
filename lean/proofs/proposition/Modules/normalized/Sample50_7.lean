import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1215694480 (.node 665121600 (.node 465585120 (.node 77597520 (.leaf 13693680) .empty) (.leaf 523783260)) (.node 783029520 (.leaf 770006160) (.leaf 931170240))) (.node 1587222000 (.node 1422621200 (.node 1319157840 (.leaf 1280359080) .empty) (.leaf 1513151640)) (.node 1962108720 (.leaf 1593733680) (.leaf 2095133040))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2871108240 (.node 2536213680 (.node 2417461200 (.node 2327925600 (.leaf 2294669520) .empty) (.leaf 2460949920)) (.node 2627230320 (.leaf 2560718160) (.leaf 2793510720))) (.node 3103900800 (.node 3000437440 (.leaf 2948705760) (.leaf 3026303280)) (.node 3272789520 (.leaf 3237932880) (.leaf 3336693360))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2128389120 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4578253680 (.node 4042125360 (.node 3924217440 (.node 3782879100 (.leaf 3724680960) .empty) (.leaf 4029102000)) (.node 4474790320 (.leaf 4190266080) (.leaf 4539454920))) (.node 5221204560 (.node 4846317840 (.leaf 4681717040) (.leaf 4852829520)) (.node 5553765360 (.leaf 5354228880) (.leaf 5587021440))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6285399120 (.node 5886326160 (.node 5795309520 (.node 5720045760 (.leaf 5676557040) .empty) (.leaf 5819814000)) (.node 6130204080 (.leaf 6052606560) (.leaf 6207801600))) (.node 6860533680 (.node 6531885360 (.leaf 6362996640) (.leaf 6595789200)) (.node 7041974940 (.leaf 6983776800) (.leaf 7183313280))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5650510320 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3601437840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8111925360 (.node 7798550760 (.node 7515874080 (.node 7449361920 (.leaf 7301221200) .empty) (.leaf 7733886160)) (.node 7940812880 (.leaf 7837349520) (.leaf 8105413680))) (.node 8812861200 (.node 8613324720 (.leaf 8147739600) (.leaf 8662333680)) (.node 8909606160 (.leaf 8846117280) (.leaf 8979141600))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10119629520 (.node 9466897440 (.node 9389299920 (.node 9311702400 (.leaf 9145422000) .empty) (.leaf 9415165760)) (.node 9622092480 (.leaf 9544494960) (.leaf 9723566160))) (.node 10547293680 (.node 10442409120 (.leaf 10301070780) (.leaf 10448277840)) (.node 10708457760 (.leaf 10560317040) (.leaf 10774969920))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9078909840 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12071957040 (.node 11371021200 (.node 11199908720 (.node 11096445360 (.leaf 11057646600) .empty) (.leaf 11364509520)) (.node 11872420560 (.leaf 11814222420) (.leaf 11921429520))) (.node 12338005680 (.node 12168702000 (.leaf 12105213120) (.leaf 12238237440)) (.node 12570798240 (.leaf 12404517840) (.leaf 12648395760))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13819412880 (.node 13378725360 (.node 12803590800 (.node 12737078640 (.leaf 12725993280) .empty) (.leaf 12982662000)) (.node 13707373680 (.leaf 13579566000) (.leaf 13806389520))) (.node 14252077840 (.node 14034065760 (.leaf 13967553600) (.leaf 14148614480)) (.node 14355541200 (.leaf 14316742440) (.leaf 14623605360))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12674261600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10992982000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7288197840 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15663613680 (.node 15364308960 (.node 15131516400 (.node 15073318260 (.leaf 14788453680) .empty) (.leaf 15331052880)) (.node 15497333280 (.leaf 15427797840) (.leaf 15597101520))) (.node 15933357440 (.node 15881625760 (.leaf 15829894080) (.leaf 15907491600)) (.node 15996174480 (.leaf 15985089120) (.leaf 16062686640))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17407710320 (.node 17226649440 (.node 16966469520 (.node 16838661840 (.leaf 16241757840) .empty) (.leaf 17065485360)) (.node 17295117840 (.leaf 17293161600) (.leaf 17304246960))) (.node 17882701200 (.node 17575838280 (.leaf 17511173680) (.leaf 17614637040)) (.node 18332414100 (.leaf 18047549520) (.leaf 18590148720))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16231990320 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19244184960 (.node 18922709520 (.node 18756429120 (.node 18686893680 (.leaf 18677126160) .empty) (.leaf 18856197360)) (.node 19140721600 (.leaf 19088989920) (.leaf 19166587440))) (.node 19500853680 (.node 19321782480 (.leaf 19255270320) (.leaf 19491086160)) (.node 20097757680 (.leaf 19787367600) (.leaf 20225565360))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20873732880 (.node 20602141560 (.node 20554213680 (.node 20552257440 (.leaf 20485745280) .empty) (.leaf 20563342800)) (.node 20770269520 (.leaf 20666806160) (.leaf 20834934120))) (.node 21339318000 (.node 20951330400 (.leaf 20914573680) (.leaf 21141797040)) (.node 21849244560 (.leaf 21591509940) (.leaf 21936222000))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20324581200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18623404800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22514366160 (.node 22348085760 (.node 22192890720 (.node 22181805360 (.leaf 22115293200) .empty) (.leaf 22270488240)) (.node 22425683280 (.leaf 22399817440) (.leaf 22503280800))) (.node 23356853520 (.node 22750182000 (.leaf 22580878320) (.leaf 22759949520)) (.node 23744841120 (.leaf 23583677040) (.leaf 23811353280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24173669520 (.node 24094029960 (.node 23925902000 (.node 23861237400 (.leaf 23822438640) .empty) (.leaf 24029365360)) (.node 24141957840 (.leaf 24132828720) (.leaf 24143914080))) (.node 24850605780 (.node 24400892880 (.leaf 24210426240) (.leaf 24598413840)) (.node 25205085360 (.leaf 25195317840) (.leaf 25374389040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23813309520 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 51529317840 (.node 51369558240 (.node 25607181600 (.node 25529584080 (.leaf 25451986560) .empty) (.leaf 51235526160)) (.node 51473021600 (.leaf 51447155760) (.leaf 51524753280))) (.node 51912740880 (.node 51679948320 (.leaf 51545173680) (.leaf 51846228720)) (.node 52055997840 (.leaf 52012509120) (.leaf 52145533440))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 53050837840 (.node 52879725360 (.node 52511350320 (.node 52378326000 (.leaf 52345069920) .empty) (.leaf 52843911120)) (.node 52947374480 (.leaf 52886237040) (.leaf 52960307400))) (.node 53690429520 (.node 53193099960 (.leaf 53154301200) (.leaf 53542288800)) (.node 53949675780 (.leaf 53808337440) (.leaf 54007873920))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 52178789520 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 25440901200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21945989520 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14630117040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 54783849120 (.node 54628654080 (.node 54491366160 (.node 54473459040 (.leaf 54459765360) .empty) (.leaf 54494622000)) (.node 54706251600 (.leaf 54680385760) (.leaf 54732117440))) (.node 55171836720 (.node 54939044160 (.node 54804269520 (.leaf 54788413680) .empty) (.leaf 55105324560)) (.node 55404629280 (.leaf 55315093680) (.leaf 55437885360))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 56219403240 (.node 56103006960 (.node 55770446160 (.node 55637421840 (.leaf 55604165760) .empty) (.leaf 55870214400)) (.node 56145332880 (.leaf 56138821200) (.leaf 56206470320))) (.node 56949525360 (.node 56413397040 (.leaf 56309933680) (.leaf 56452195800)) (.node 57266969760 (.leaf 57067433280) (.leaf 57399994080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 55462827420 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 58047509520 (.node 57887749920 (.node 57750462000 (.node 57732554880 (.leaf 57671293680) .empty) (.leaf 57753717840)) (.node 57965347440 (.leaf 57939481600) (.leaf 58042944960))) (.node 58574189520 (.node 58430932560 (.leaf 58376157840) (.leaf 58557910320)) (.node 58696981200 (.leaf 58663725120) (.leaf 58721923260))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 59672492880 (.node 59397917040 (.node 59129310240 (.node 59029542000 (.leaf 58896517680) .empty) (.leaf 59362102800)) (.node 59478499080 (.leaf 59465566160) (.leaf 59569029520))) (.node 60326529120 (.node 60138078000 (.leaf 59711291640) (.leaf 60208621200)) (.node 60659089920 (.leaf 60526065600) (.leaf 60914053200))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 58863261600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 57654957360 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 61306605360 (.node 61146845760 (.node 61012813680 (.node 61009557840 (.leaf 60991650720) .empty) (.leaf 61069248240)) (.node 61224443280 (.leaf 61198577440) (.leaf 61302040800))) (.node 61833285360 (.node 61690028400 (.leaf 61635253680) (.leaf 61817006160)) (.node 61956077040 (.leaf 61922820960) (.leaf 61981019100))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 63397173840 (.node 62724662000 (.node 62388406080 (.node 62288637840 (.leaf 62155613520) .empty) (.leaf 62621198640)) (.node 62828125360 (.leaf 62737594920) (.leaf 62931588720))) (.node 63797413680 (.node 63467717040 (.leaf 63444926160) (.leaf 63785161440)) (.node 64250746560 (.leaf 63918185760) (.leaf 64268653680))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 62122357440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 65215172880 (.node 64894349520 (.node 64483539120 (.node 64405941600 (.leaf 64328344080) .empty) (.leaf 64561136640)) (.node 65092381200 (.leaf 65076102000) (.leaf 65181916800))) (.node 65414709360 (.node 65240114940 (.leaf 65222997840) (.leaf 65381453280)) (.node 65647501920 (.leaf 65547733680) (.leaf 65714014080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 67044257280 (.node 66345879600 (.node 66087221200 (.node 65996690760 (.leaf 65983757840) .empty) (.leaf 66190684560)) (.node 66704022000 (.leaf 66656269680) (.leaf 66726812880))) (.node 67527749520 (.node 67177281600 (.leaf 67056509520) (.leaf 67509842400)) (.node 67587439920 (.leaf 67531005360) (.leaf 67613305760))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 65880294480 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 64271909520 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 60930389520 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 68499210780 (.node 68335197840 (.node 67897830000 (.node 67820232480 (.leaf 67742634960) .empty) (.leaf 68153445360)) (.node 68474268720 (.leaf 68351477040) (.leaf 68482093680))) (.node 68906597760 (.node 68673805200 (.leaf 68640549120) (.leaf 68806829520)) (.node 69139390320 (.leaf 68973109920) (.leaf 69242853680))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 70768938240 (.node 69963117840 (.node 69915365520 (.node 69449780400 (.leaf 69346317040) .empty) (.leaf 69923533680)) (.node 70303353120 (.leaf 70012362420) (.leaf 70436377440))) (.node 70872401600 (.node 70790101200 (.leaf 70786845360) (.leaf 70846535760)) (.node 71001730800 (.leaf 70924133280) (.leaf 71156925840))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 69255786600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 72501949520 (.node 72069837840 (.node 71932901040 (.node 71741189520 (.leaf 71733364560) .empty) (.leaf 72065925360)) (.node 72232205760 (.leaf 72165693600) (.leaf 72398486160))) (.node 73174461360 (.node 72605412880 (.leaf 72514882440) (.leaf 72708876240)) (.node 73222213680 (.leaf 73182629520) (.leaf 73271458260))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 74260826640 (.node 74079765760 (.node 74045941200 (.node 74028034080 (.leaf 73695473280) .empty) (.leaf 74049197040)) (.node 74131497440 (.leaf 74105631600) (.leaf 74183229120))) (.node 75191996880 (.node 74853389520 (.leaf 74416021680) (.leaf 75000285360)) (.node 75328933680 (.leaf 75325021200) (.leaf 75424789440))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 73562448960 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 71594293680 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 76821544800 (.node 76049653680 (.node 75773978280 (.node 75761045360 (.leaf 75657582000) .empty) (.leaf 75864508720)) (.node 76481309520 (.leaf 76433557200) (.leaf 76530554100))) (.node 77308292880 (.node 77287129920 (.leaf 76954569120) (.leaf 77305037040)) (.node 77364727440 (.leaf 77338861600) (.leaf 77442324960))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 78800281560 (.node 78584117040 (.node 78112485360 (.node 77985507600 (.leaf 77675117520) .empty) (.leaf 78451092720)) (.node 78683885280 (.leaf 78588029520) (.leaf 78750397440))) (.node 79033074120 (.node 78916677840 (.leaf 78813214480) (.leaf 79020141200)) (.node 79249238640 (.leaf 79149470400) (.leaf 79308749520))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 77519922480 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 80779018320 (.node 80546225760 (.node 80391030720 (.node 79789649940 (.leaf 79740405360) .empty) (.leaf 80468628240)) (.node 80623823280 (.leaf 80597957440) (.leaf 80701420800))) (.node 81710188560 (.node 81352046160 (.leaf 80934213360) (.leaf 81371581200)) (.node 81847125360 (.leaf 81843212880) (.leaf 81942981120))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 82641358800 (.node 82292169960 (.node 82175773680 (.node 82072310320 (.leaf 82059377400) .empty) (.leaf 82279237040)) (.node 82408566240 (.leaf 82342054080) (.leaf 82508334480))) (.node 83417334000 (.node 82999501200 (.leaf 82979966160) (.leaf 83048745780)) (.node 83727724080 (.leaf 83650126560) (.leaf 83805321600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 82009493280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 79720870320 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 75491301600 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 67665037440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 54395861520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 50 7 25451986560) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (50 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 15907491600 =
      [0, 465585120, 1241560320, 26693546880, 26693546880, 27159132000, 39885125280, 40040320320, 40661100480, 41592270720, 54007873920, 73407253920, 74028034080, 77597520000, 78063105120, 78683885280, 93117024000, 93427414080, 98859240480, 99790410720, 112516404000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 50 7 15907491600 = 25451986560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 50 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 50 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 50 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 50 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 50 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 50 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 50 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 50 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 50 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 50 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 50 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 50 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 50 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 50 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 50 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 50 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 50 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 50 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 50 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 50 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 50 7 20 phases = true := by
  decide +kernel

theorem exactSample_50_7 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((25451986560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 50 7 (by decide) 25451986560 15907491600 phases ?_ phasesBound witnessGap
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
