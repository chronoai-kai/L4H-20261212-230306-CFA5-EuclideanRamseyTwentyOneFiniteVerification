import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 957036080 (.node 594914320 (.node 407386980 (.node 369729360 (.leaf 232792560) .empty) (.leaf 465585120)) (.node 775975200 (.leaf 631865520) (.leaf 931170240))) (.node 1463267520 (.node 1263731040 (.node 1163962800 (.leaf 1020705840) .empty) (.leaf 1319157840)) (.node 1629547920 (.leaf 1513151640) (.leaf 1656935280))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 2294669520 (.node 2250328080 (.node 1862340480 (.leaf 1808619120) .empty) (.leaf 2269727460)) (.node 2489089680 (.leaf 2327925600) (.leaf 2518392240))) (.node 3026303280 (.node 2693742480 (.leaf 2638315680) (.leaf 2793510720)) (.node 3277002960 (.leaf 3237932880) (.leaf 3325608000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1798851600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4319595280 (.node 4055491440 (.node 3724680960 (.node 3647083440 (.leaf 3375492120) .empty) (.leaf 3957473520)) (.node 4112668560 (.leaf 4094410320) (.leaf 4190266080))) (.node 4681717040 (.node 4500656160 (.leaf 4356546480) (.leaf 4655851200)) (.node 4803991920 (.leaf 4745386800) (.leaf 4862777920))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5523532560 (.node 5354228880 (.node 5187948480 (.node 5043838800 (.leaf 5011166160) .empty) (.leaf 5237832600)) (.node 5387484960 (.leaf 5381616240) (.leaf 5405960560))) (.node 6019350480 (.node 5587021440 (.leaf 5533300080) (.leaf 5975009040)) (.node 6243073200 (.leaf 6052606560) (.leaf 6362996640))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4888643760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3336693360 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7249825440 (.node 7001683920 (.node 6725118400 (.node 6668822160 (.leaf 6518191680) .empty) (.leaf 6750984240)) (.node 7061374320 (.leaf 7050288960) (.leaf 7100173080))) (.node 7809132240 (.node 7682154480 (.leaf 7449361920) (.leaf 7789597200)) (.node 7914947040 (.leaf 7837349520) (.leaf 7956028080))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8962513560 (.node 8528672880 (.node 8225337120 (.node 8205937740 (.leaf 8081227440) .empty) (.leaf 8406398000)) (.node 8768519760 (.leaf 8587458880) (.leaf 8912629440))) (.node 9248213520 (.node 9112165920 (.leaf 9078909840) (.leaf 9130641520)) (.node 9311702400 (.leaf 9257981040) (.leaf 9691521840))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8044276240 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10475665200 (.node 10068278220 (.node 9967754160 (.node 9777287520 (.leaf 9744031440) .empty) (.leaf 10045894320)) (.node 10143104400 (.leaf 10087677600) (.leaf 10393503120))) (.node 10811921120 (.node 10726364880 (.leaf 10647196560) (.leaf 10786055280)) (.node 10974506400 (.leaf 10824854040) (.leaf 11174042880))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12131078960 (.node 11805908400 (.node 11639628000 (.node 11562030480 (.leaf 11533813200) .empty) (.leaf 11680709040)) (.node 11930618700 (.leaf 11872420560) (.leaf 11950018080))) (.node 12493200720 (.node 12204981360 (.leaf 12182810640) (.leaf 12253353840)) (.node 12687194520 (.leaf 12674261600) (.leaf 12803590800))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11514278160 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9699690000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6418423440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13501968480 (.node 13036383360 (.node 12972894480 (.node 12967914960 (.leaf 12855322480) .empty) (.leaf 12982662000)) (.node 13269175920 (.leaf 13217444240) (.leaf 13424370960))) (.node 13812358560 (.node 13770575280 (.leaf 13579566000) (.leaf 13792959180)) (.node 14200346160 (.leaf 13867785360) (.leaf 14255120880))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15364308960 (.node 15238959120 (.node 14699187360 (.node 14549535000 (.leaf 14538953520) .empty) (.leaf 14898723840)) (.node 15286711440 (.leaf 15258494160) (.leaf 15327552240))) (.node 15907491600 (.node 15597101520 (.leaf 15530589360) (.leaf 15655299660)) (.node 15978034800 (.leaf 15929662320) (.leaf 16026872400))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14536602080 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 17149051920 (.node 16580003440 (.node 16528271760 (.node 16411875480 (.leaf 16283226960) .empty) (.leaf 16561527840)) (.node 16761064320 (.leaf 16692595920) (.leaf 16942125200))) (.node 17544093840 (.node 17304246960 (.leaf 17226649440) (.leaf 17495256240)) (.node 17614637040 (.leaf 17592466320) (.leaf 17925027120))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 37733557680 (.node 37324407120 (.node 18283169520 (.node 18263634480 (.leaf 17991539280) .empty) (.leaf 18623404800)) (.node 37645882560 (.leaf 37595998440) (.leaf 37694487600))) (.node 38164286160 (.node 37871673840 (.leaf 37845419040) (.leaf 37945187280)) (.node 38333174880 (.leaf 38177979840) (.leaf 38453098320))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 17979801840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16217881680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 39458338920 (.node 39031552560 (.node 38701763100 (.node 38676821040 (.leaf 38643564960) .empty) (.leaf 38827348560)) (.node 39341942640 (.leaf 39172638960) (.leaf 39451492080))) (.node 39807527760 (.node 39652332720 (.leaf 39508223040) (.leaf 39707759520)) (.node 40014454480 (.leaf 39950784720) (.leaf 40040320320))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 41320679400 (.node 40738698000 (.node 40557637120 (.node 40376576240 (.leaf 40339625040) .empty) (.leaf 40564103580)) (.node 41100819760 (.leaf 41049088080) (.leaf 41281880640))) (.node 41669868240 (.node 41458238640 (.leaf 41437075680) (.leaf 41570100000)) (.node 41902660800 (.leaf 41888967120) (.leaf 42057855840))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 40195515360 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 43066623600 (.node 42426444060 (.node 42401502000 (.node 42207081840 (.leaf 42177779280) .empty) (.leaf 42419977600)) (.node 42800574960 (.leaf 42756233520) (.leaf 42994995120))) (.node 43299416160 (.node 43176173040 (.leaf 43144221120) (.leaf 43183019880)) (.node 43432440480 (.leaf 43377013680) (.leaf 43507704240))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 44463378960 (.node 43765001280 (.node 43739135440 (.node 43675465680 (.leaf 43631976960) .empty) (.leaf 43743838320)) (.node 44101257200 (.leaf 43920196320) (.leaf 44282318080))) (.node 45182919600 (.node 45006561600 (.leaf 44825500720) (.leaf 45161756640)) (.node 45394549200 (.leaf 45294780960) (.leaf 45494317440))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 43532208720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 42135453360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 38482400880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12836846880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 46525255920 (.node 46126182960 (.node 45860134320 (.node 45782536800 (.leaf 45750584880) .empty) (.leaf 45931762800)) (.node 46480914480 (.leaf 46170524400) (.leaf 46506780320))) (.node 46868902080 (.node 46748978640 (.leaf 46719676080) (.leaf 46791304560)) (.node 47157121440 (.leaf 47024097120) (.leaf 47256889680))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 48369120800 (.node 47825938160 (.node 47606078520 (.node 47489682240 (.leaf 47468519280) .empty) (.leaf 47644877280)) (.node 48188059920 (.leaf 47877669840) (.leaf 48362654340))) (.node 48886437600 (.node 48587132880 (.leaf 48550181680) (.leaf 48731242560)) (.node 48912303440 (.leaf 48907600560) (.leaf 48975973200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 47356657920 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 49850863920 (.node 49468419000 (.node 49274425200 (.node 49218998400 (.leaf 49143734640) .empty) (.leaf 49352022720)) (.node 49507217760 (.leaf 49475265840) (.leaf 49584815280))) (.node 50231461280 (.node 50099409360 (.leaf 49895205360) (.leaf 50224994820)) (.node 50444357040 (.leaf 50249936880) (.leaf 50473659600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 51602350800 (.node 51193200240 (.node 50981570640 (.node 50762471760 (.leaf 50748778080) .empty) (.leaf 51081338880)) (.node 51280875360 (.leaf 51232270320) (.leaf 51330759480))) (.node 52145533440 (.node 52049677680 (.leaf 51912740880) (.leaf 52087335300)) (.node 52311813840 (.leaf 52274862640) (.leaf 52455923520))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 50593583040 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 49119230160 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 53478799920 (.node 52999106160 (.node 52843911120 (.node 52700654160 (.leaf 52636984400) .empty) (.leaf 52943679360)) (.node 53193099960 (.leaf 53143215840) (.leaf 53309496240))) (.node 54007873920 (.node 53949675780 (.leaf 53619886320) (.leaf 53974617840)) (.node 54198340560 (.leaf 54169038000) (.leaf 54318264000))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 55055440440 (.node 54917881200 (.node 54779765040 (.node 54706251600 (.leaf 54487152720) .empty) (.leaf 54806019840)) (.node 55005556320 (.leaf 54956951280) (.leaf 55016641680))) (.node 55735439760 (.node 55404629280 (.leaf 55327031760) (.leaf 55637421840)) (.node 55792616880 (.leaf 55774358640) (.leaf 55812016260))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 54473459040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 56568592080 (.node 56335799520 (.node 56103006960 (.node 56036494800 (.leaf 55999543600) .empty) (.leaf 56180604480)) (.node 56425335120 (.leaf 56361665360) (.leaf 56483940240))) (.node 57034177200 (.node 56867896800 (.leaf 56723787120) (.leaf 56917780920)) (.node 57203480880 (.leaf 57061564560) (.leaf 57213248400))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 58405066720 (.node 58042944960 (.node 57732554880 (.node 57699298800 (.leaf 57654957360) .empty) (.leaf 57923021520)) (.node 58198140000 (.leaf 58098371760) (.leaf 58348770480))) (.node 58730237280 (.node 58642562160 (.leaf 58430932560) (.leaf 58681632240)) (.node 58780121400 (.leaf 58741322640) (.leaf 58929773760))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 57266969760 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 55870214400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 52611118560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 60086346320 (.node 59724224560 (.node 59517297840 (.node 59469545520 (.leaf 59362102800) .empty) (.leaf 59594895360)) (.node 59905285440 (.leaf 59761175760) (.leaf 60060480480))) (.node 60293273040 (.node 60208621200 (.leaf 60150016080) (.leaf 60267407200)) (.node 60448468080 (.leaf 60415795440) (.leaf 60592577760))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 61379638320 (.node 60928161840 (.node 60792114240 (.node 60786245520 (.leaf 60758858160) .empty) (.leaf 60810589840)) (.node 60991650720 (.leaf 60937929360) (.leaf 61371470160))) (.node 61748226540 (.node 61457235840 (.leaf 61423979760) (.leaf 61647702480)) (.node 61823052720 (.leaf 61767625920) (.leaf 62073451440))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 60642461880 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 63194226480 (.node 62504802360 (.node 62454918240 (.node 62406313200 (.leaf 62155613520) .empty) (.leaf 62466003600)) (.node 62853991200 (.leaf 62654454720) (.leaf 63086783760))) (.node 63360657360 (.node 63241978800 (.leaf 63213761520) (.leaf 63319576320)) (.node 63552368880 (.leaf 63485856720) (.leaf 63610567020))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 64535270800 (.node 64354209920 (.node 63933302160 (.node 63884929680 (.leaf 63811027280) .empty) (.leaf 64173149040)) (.node 64483539120 (.leaf 64367142840) (.leaf 64516795200))) (.node 64716331680 (.node 64652842800 (.leaf 64647863280) (.leaf 64662610320)) (.node 65104319280 (.leaf 64897392560) (.leaf 65148660720))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 63629966400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 62129747680 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 66218901840 (.node 65547733680 (.node 65472907500 (.node 65450523600 (.leaf 65259514320) .empty) (.leaf 65492306880)) (.node 66051825840 (.leaf 65880294480) (.leaf 66216550400))) (.node 66811464720 (.node 66379135680 (.leaf 66229483320) (.leaf 66578672160)) (.node 66938442480 (.leaf 66918907440) (.leaf 66966659760))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 67609610640 (.node 67335247980 (.node 67210537680 (.node 67085338320 (.leaf 67044257280) .empty) (.leaf 67277049840)) (.node 67535708240 (.leaf 67354647360) (.leaf 67587439920))) (.node 68078890880 (.node 67706820720 (.leaf 67657983120) (.leaf 67897830000)) (.node 68208220080 (.leaf 68091823800) (.leaf 68241476160))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 67007500560 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 69175204560 (.node 68622073520 (.node 68387291280 (.node 68377523760 (.leaf 68372544240) .empty) (.leaf 68441012640)) (.node 68906597760 (.leaf 68829000240) (.leaf 68984195280))) (.node 69604975440 (.node 69272414640 (.leaf 69197588460) (.leaf 69294585360)) (.node 69943582800 (.leaf 69659750160) (.leaf 69954164280))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 71312120880 (.node 70768938240 (.node 70663123440 (.node 70643588400 (.leaf 70303353120) .empty) (.leaf 70691340720)) (.node 70946956080 (.leaf 70935218640) (.leaf 71001730800))) (.node 71622510960 (.node 71382664080 (.leaf 71334291600) (.leaf 71431501680)) (.node 71984632720 (.leaf 71687856240) (.leaf 72165693600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 70103816640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 68259951760 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 65181916800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 59129310240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 45627341760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 46 111 24908803920) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (46 * maximumGapScale : ℕ) 21
      (111 * (maximumGapScale / 10) : ℕ) 67044257280 =
      [0, 8613324720, 14200346160, 22348085760, 33754921200, 58663725120, 58663725120, 59594895360, 65181916800, 66345879600, 67975427520, 79149470400, 83805321600, 84969284400, 87762795120, 89625135600, 98005667760, 100566385920, 101730348720, 102428726400, 106386199920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 46 111 67044257280 = 24908803920 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 46 111 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 46 111 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 46 111 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 46 111 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 46 111 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 46 111 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 46 111 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 46 111 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 46 111 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 46 111 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 46 111 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 46 111 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 46 111 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 46 111 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 46 111 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 46 111 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 46 111 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 46 111 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 46 111 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 46 111 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 46 111 20 phases = true := by
  decide +kernel

theorem exactSample_46_111 :
    ramseyMaxGap ((46 : ℕ) : ℝ) 21 (((111 : ℕ) : ℝ)/10) =
      ((24908803920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 46 111 (by decide) 24908803920 67044257280 phases ?_ phasesBound witnessGap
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
