#!/bin/bash
# mkpom.sh <id> <owlapi-version> <dep groupId:artifactId:version> [more deps...] > pom.xml
# Builds one fat jar per reasoner: the reasoner, its transitive dependencies minus
# every net.sourceforge.owlapi artifact, plus owlapi-distribution <owlapi-version>.
id=$1; ov=$2; shift 2
deps=""
for d in "$@"; do IFS=: read g a v <<<"$d"
deps="$deps<dependency><groupId>$g</groupId><artifactId>$a</artifactId><version>$v</version><exclusions><exclusion><groupId>net.sourceforge.owlapi</groupId><artifactId>*</artifactId></exclusion></exclusions></dependency>"
done
cat <<P
<project xmlns="http://maven.apache.org/POM/4.0.0"><modelVersion>4.0.0</modelVersion>
<groupId>org.kmbenchmark</groupId><artifactId>runner-$id</artifactId><version>1</version>
<properties><maven.compiler.release>11</maven.compiler.release><project.build.sourceEncoding>UTF-8</project.build.sourceEncoding></properties>
<dependencies><dependency><groupId>net.sourceforge.owlapi</groupId><artifactId>owlapi-distribution</artifactId><version>$ov</version></dependency>$deps</dependencies>
<build><sourceDirectory>../src/main/java</sourceDirectory><plugins>
<plugin><artifactId>maven-compiler-plugin</artifactId><version>3.13.0</version></plugin>
<plugin><artifactId>maven-assembly-plugin</artifactId><version>3.7.1</version>
<configuration><descriptorRefs><descriptorRef>jar-with-dependencies</descriptorRef></descriptorRefs><finalName>runner-$id</finalName><appendAssemblyId>false</appendAssemblyId></configuration>
<executions><execution><phase>package</phase><goals><goal>single</goal></goals></execution></executions></plugin>
</plugins></build></project>
P
