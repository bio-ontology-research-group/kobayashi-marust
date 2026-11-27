import org.junit.runner.*;
public class SelectedJUnit {public static void main(String[] args) throws Exception {
 int failures=0;for(int i=1;i<args.length;i++) {
  Result result=new JUnitCore().run(Request.method(Class.forName(args[0]),args[i]));
  System.out.println(args[i]+": "+result.getRunCount()+" run, "+result.getFailureCount()+" failures");
  for(Object f:result.getFailures())System.out.println(f);
  failures+=result.getFailureCount();
 }if(failures!=0)System.exit(1);
}}